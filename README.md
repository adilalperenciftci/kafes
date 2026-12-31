# kafes

Take a program that keeps a secret and replace it, while it runs, with a new version that also keeps the secret. The secret can still leak.

![A wall of 1s. As the update moves across it, 0s appear and form a picture of a cat.](leak.gif)

That's 32,400 copies of one small program, each holding one pixel of a picture as its secret. The old version prints 1 everywhere, and so does the new one when it starts fresh. Update the running copies and the picture is in the output. (The cat is Chelsea, photographed by Stefan van der Walt, CC0.)

`43710` is a two-state program written as a 16-bit table, and `17930` is its update. With public input 0:

```
$ python3 test/leak.py
secret  old output  state kept  new output, fresh  new output, state kept
     0           1           0                  1                       1
     1           1           1                  1                       0
```

The old version stores something about the secret and never shows it. The new version leaks in state 1, and started fresh it never reaches state 1. If the running program switches from one to the other without a reset, the last column gives the secret away.

Lean 4 checks both halves in `lean/Cekirdek/Sonlu.lean`: `both_tables_semantically_safe` says that each version is safe from its start, and `migrated_tables_leak` says that the switch leaks. The leak is proved without any axiom. Everything else uses at most the three standard ones, `propext`, `Classical.choice` and `Quot.sound`.

The rest of the repo is a gate for such updates. It compares every pair of states the old version could be in under two different secrets, and lets the update through only if the new version treats them alike from then on. `infinite_updates_safe` in `lean/Cekirdek/Kapi.lean` proves that this is enough. An attacker who sees the outputs and writes every update still can't make the output depend on the secret, however many updates there are. That file has 151 lines and contains the whole model, so it's the place to start reading.

The gate also runs as a program, `kapi`. It reads one JSON request per line:

```
> {"action":"start","program":43710}
< {"accepted":true,"action":"start","certificate":15}
> {"action":"step","public":0,"secret":1}
< {"action":"step","output":1}
> {"action":"update","program":17930,"migration":2}
< {"accepted":false,"action":"update","reason":"no valid certificate and state bridge"}
```

`t1_gate_noninterference` in `lean/Cekirdek/Oturum.lean` covers the code behind it, up to JSON parsing and I/O.

## Limits

This is a model. `kapi` handles two-state programs and nobody has put it in front of a real product. Timing, caches and the rest of the hardware are out of scope.

The attacker must not know the secret. Someone who does can send it out by choosing between two harmless updates, and `d2_zero_leak_fails_with_two_accepted_updates` proves that too. A program that writes its own updates while it can see the secret falls under this case.

The proof of the main theorem is a short induction, because the hard condition sits in what the gate has to check. For programs with unbounded state there is no checker that always answers and is always right (`no_total_exact_checker`).

Leaks across updates were studied before for changing security policies: Hicks, Tse, Hicks and Zdancewic, *Dynamic Updating of Information-Flow Policies* (FCS 2005), and Swamy, Hicks, Tse and Zdancewic, *Managing Policy Updates in Security-Typed Languages* (CSFW 2006). Here the program and its live state change, and the policy stays the same.

`lean/AritmetikLob` is a side project: Löb's theorem inside an arithmetic theory, for one particular proof checker. It isn't connected to the gate.

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. `Cekirdek` doesn't import Mathlib.

```
cd lean
lake exe cache get
lake build Cekirdek Sinir kapi
lake env lean Aksiyomlar.lean
python3 ../test/compare.py
```

The last line compares the gate with a separate Python version of the check, on all 65,536 programs and 200,000 random updates. With `--pairs 1000000` it takes a few minutes and also finds no difference.

AI models wrote the proofs, and Lean checked them. File names are Turkish; "kafes" means cage.
