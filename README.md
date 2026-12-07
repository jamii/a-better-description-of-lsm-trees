# a-better-description-of-lsm-trees

Lean implementations of four lsm trees, with proofs of their asymptotics.

* Algorithm 0, [KeyCount](Lsm/KeyCount.lean): when level i has more than 2^i keys, merge all the runs on that level and put the result on level i+1. If the result is empty, throw it away.
* Algorithm 1, [RunCount](Lsm/RunCount.lean): when a level has two runs, merge them and put the result on the next level.
* Algorithm 2, [KeepSmall](Lsm/KeepSmall.lean): when level i has two runs, merge them. If the result has at most 2^i keys, keep it on level i, otherwise move it to level i+1.
* Algorithm 3, [Clock](Lsm/Clock.lean): after the Nth operation, for the largest i such that 2^i divides N, merge levels 0 through i. Put the result on the lowest level j such that it has at most 2^j keys.

To check the proofs:

```
nix-shell --run 'lake build'
```

## Results

* n_total is the number of operations so far (inserts and deletes).
* n is the number of keys in the collection.
* n_max is the largest that n has ever been.
* n_last is n at the time of the last full merge (for lag, the last full merge before the delete).
* Read is the number of keys looked at to read one key, using a binary search of every run.
* Write is the number of entries written divided by the number of operations, over a window of operations, as the size of the window goes to infinity. For write, n is the maximum number of keys in the collection at any point in the window.
* Space is the total number of entries in all runs.
* Lag is the number of operations between deleting a key and all of its entries being removed from storage.

|   | Read | Write | Space | Lag |
|---|---|---|---|---|
| 0 | n_max * 2^sqrt(2 log(n_total / n_max)) | log(n) | n_max * 2^sqrt(2 log(n_total / n_max)) | unbounded |
| 1 | log(n_total) * log(n_max) | log(n) | n_max * (1 + log(n_total / n_max)) | n_total |
| 2 | log(n_max)^2 | log(n) | n_max | unbounded |
| 3 | log(n_last)^2 | log(n) | n_last | n_last |

In algorithm 3, if n shrinks then n_last catches up within 2 * n_max operations (`Clock.recovers`).

|   | Upper bound | Tight |
|---|---|---|
| 0 read  | `KeyCount.lookupCost_le`  | `KeyCount.reads_tight` |
| 0 write | `KeyCount.write_amp_le`   | `KeyCount.write_amp_tight` |
| 0 space | `KeyCount.space_le`       | `KeyCount.space_tight`, `KeyCount.stuck_forever` |
| 0 lag   | none                      | `KeyCount.stuck_forever` |
| 1 read  | `RunCount.lookupCost_le`  | `RunCount.lookupCost_tight` |
| 1 write | `RunCount.write_amp_le`   | `RunCount.write_amp_tight` |
| 1 space | `RunCount.space_le`       | `RunCount.space_amp_tight` |
| 1 lag   | `RunCount.lag_le`         | `RunCount.lag_tight` |
| 2 read  | `KeepSmall.lookupCost_le` | `KeepSmall.lookupCost_tight` |
| 2 write | `KeepSmall.write_amp_le`  | `KeepSmall.write_amp_tight` |
| 2 space | `KeepSmall.space_le`      | `KeepSmall.stuck_forever` |
| 2 lag   | none                      | `KeepSmall.stuck_forever` |
| 3 read  | `Clock.lookupCost_last_full_merge` | `Clock.lookupCost_tight` |
| 3 write | `Clock.write_amp_le`      | `Clock.write_amp_tight` |
| 3 space | `Clock.last_full_merge`   | `Clock.space_amp_tight` |
| 3 lag   | `Clock.lag_last_full_merge` | `Clock.lag_tight` |

Core lean doesn't have limits or square roots:

* The write theorems say that the number of entries written over a window of size W is at most W * O(log(n)) + C, where C doesn't depend on W.
* The read and space theorems for algorithm 0 say that the bound is n_max * 2^k, where 2^(k * (k-1) / 2) is about n_total / n_max.

Other results:

* Reads return the right answer (`correct`, in each file).
* If there are no deletes then all the algorithms have exactly the same runs at all times (`same_state`, in each file).
* In algorithm 3, levels never contain more than one run (`Clock.one_per_level`).
* Algorithm 3 can also be described without using levels. After the Nth operation, for the largest i such that 2^i divides N, merge the oldest run with at most 2^i keys with all newer runs (`Clock.listState_eq`).

## Generalization

[General](Lsm/General.lean) generalizes algorithm 3. For each i such that F^i > K, every RF^(i-1) operations we take the oldest run with at most F^i keys and merge it with all newer runs. F >= 2 is the fanout. 1 <= R <= F is the number of runs per level. K >= 1 is the size of level 0.

|   | Upper bound |   |
|---|---|---|
| Read (runs) | R (K + log_F(n_last / K)) | `General.last_full_merge`, `General.reads_le` |
| Read (keys) | RK + (1 + R log_F(n_last / K)) log_2(R max(K, n_last)) | `General.lookupCost_last_full_merge` |
| Write | (1 + F/R) (1 + log_F(2n / K)) | `General.write_amp_le` |
| Space | n_last + R max(K, n_last) | `General.last_full_merge` |
| Lag | R max(K, n_last) | `General.lag_last_full_merge`, `General.mvcc_lag` |

Logs are rounded up, and are at least 0. Write only counts entries written by merges. These bounds are not proved to be tight.

## Mvcc

All of the upper bounds, except for lag (see below), are proved for any `Workload`, which includes mvcc workloads ([Mvcc](Lsm/Mvcc.lean)). For mvcc, n is the number of rows needed to represent the version history.

* In algorithm 3, reads return the same answer as if we had kept every version (`Mvcc.clock_correct`).
* In algorithm 3, once every version of a row is old enough and they all cancel out, they will all be removed from storage within 2 * n_last operations (`Mvcc.clock_lag`).
* In algorithm 1, once every version of a row is old enough and they all cancel out, they will all be removed from storage by the time n_total doubles (`Mvcc.runCount_lag`). This is tight (`Mvcc.runCount_lag_tight`).
* In algorithm 2, we don't need to shrink the collection to get stuck. If we update every key once per version for R versions, and after that only update one key per version, then we can store old versions forever (`Mvcc.keepSmall_stuck`).

## Limits

* The read lower bounds for 2 and 3 use an insert-only workload, where n = n_total.
* The space lower bound for 0 is proved separately for n_max / n and for 2^sqrt(2 log(n_total / n_max)), but not for the combination.
* The read lower bound for 0 has n_total / n_max^2 instead of n_total / n_max. For fixed n_max the ratio between the two tends to 1 as n_total tends to infinity.
