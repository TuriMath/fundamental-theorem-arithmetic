# Fundamental theorem of arithmetic

**Statement.** Every integer greater than 1 is a product of primes, uniquely up to order.

**Source.** Wikipedia, "Fundamental theorem of arithmetic"; Freek Wiedijk, *Formalizing 100 Theorems*, item 80.

**Status.** verified, Tier 0. This one is calibration: Mathlib already has the result, and we re-proved it to test the pipeline.

This is a machine-checked proof in Lean 4 and Mathlib, from [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

## What is here

| File | What it is |
|---|---|
| [`Theorems/FundamentalTheoremArithmetic/A.lean`](Theorems/FundamentalTheoremArithmetic/A.lean) | The statement, formalized independently by one agent |
| [`Theorems/FundamentalTheoremArithmetic/B.lean`](Theorems/FundamentalTheoremArithmetic/B.lean) | The statement, formalized independently by a second agent, blind to the first |
| [`Theorems/FundamentalTheoremArithmetic/Equiv.lean`](Theorems/FundamentalTheoremArithmetic/Equiv.lean) | Proof that A and B say the same thing |
| [`Theorems/FundamentalTheoremArithmetic/Proof.lean`](Theorems/FundamentalTheoremArithmetic/Proof.lean) | The proof of the theorem |
| [`data/tasks/FundamentalTheoremArithmetic.json`](data/tasks/FundamentalTheoremArithmetic.json) | Metadata: attempts, Mathlib lemmas used, notes |
| [`locked.txt`](locked.txt) | Hashes of A, B and Equiv. They may never change once locked |

## How it was proved

Did not use Nat.primeFactorsList / primeFactorsList_unique. Existence: strong induction via a prime divisor. Uniqueness: induction on one list with Euclid's lemma, then cancel.

Mathlib lemmas used: `Nat.exists_prime_and_dvd`, `Nat.Prime.dvd_mul`, `Nat.prime_dvd_prime_iff_eq`, `Nat.Prime.two_le`, `Nat.Prime.pos`, `Nat.strong_induction_on`, `List.perm_cons_erase`, `List.Perm.prod_eq`, `List.Perm.cons`, `List.erase_subset`, `Nat.eq_of_mul_eq_mul_left`, `Nat.dvd_one`.

## Checking it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

The gate rejects any `sorry`, any axiom beyond Lean's three standard ones, any proof that does not prove exactly statement A, and any change to a locked file. CI runs it on every push. Toolchain and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`.
