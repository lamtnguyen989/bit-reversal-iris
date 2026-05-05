# Bit-reversal seperation logic in Iris

This is my final project for CS 472 at UIC focusing in proving correctness of aspects suyrrounding the [bit-reversal](https://en.wikipedia.org/wiki/Bit-reversal_permutation) using separation logic in Iris. All works are in `bit-reversal.v` which is divided into 3 sections:

## Definitions 
This sections mainly lays out the main definitions for the routines that will be proven throughout the project which are

-  `pow2 n` which computes the power of 2 corresponding to the value n (i.e. 2^n).
-  `swap a i j` which swaps `a[i]` and `a[j]`.
-  `bit_reversal_val n i` which defines the computation for the bit-reversal of the value `i` with respect to `n` bits.
-  `bit_rev_perm_worker a n i` which is the routine in which parallel computing models of the bit-reversal permutation algorithm often defined for and executes when ran on an array or list (of size 2^n) on the value `a[i]` for a thread. (This is technically defined in a later
section.)

## Specs and Proofs
This section as name suggests is just verifying the definitions stated above. The main specifications that we will proving are 
- For `pow2`:
```coq
Lemma pow2_spec (n : nat) :
  {{{ True }}} 
    pow2 #n 
  {{{ RET #(2 ^ n); True }}}.
```

- For `swap`:
```coq
Lemma swap_spec (l : loc) (i j : Z) (v1 v2 : val) :
  i ≠ j →
  {{{ (l +ₗ i) ↦ v1 ∗ (l +ₗ j) ↦ v2 }}}
    swap #l #i #j
  {{{ RET #(); (l +ₗ i) ↦ v2 ∗ (l +ₗ j) ↦ v1 }}}.
```

- For `bit_reversal_val`:
```coq
Fixpoint bit_rev (n : nat) (i : nat) : nat :=
  match n with
  | 0 => 0
  | S n' => (i mod 2) * 2^n' + bit_rev n' (i / 2)
  end.

Lemma bit_rev_val_spec (n : nat)  (i : nat) :
  {{{ True }}}
    bit_rev_val #n #i
  {{{ RET #(bit_rev n i); True }}}.
``` 

##  Bit Reversal Invariants
Finally for the last part, based on the definition of `bit_rev_perm_worker`, we can easily conclude that one of invariants for concurrency could be that of if an index is less than its bit-reversal then we swap the values of the index with  the value at the bit-reversal of the index, else we will do nothing. In Iris terms,
```coq
Lemma bit_rev_worker_spec (l : loc) (n i : nat) (v1 v2 : val) :
  let j := bit_rev n i in
  i ≠ j →
  {{{ (l +ₗ i) ↦ v1 ∗ (l +ₗ j) ↦ v2 }}}
    bit_rev_perm_worker #l #n #i
  {{{ 
      RET #();
      (if bool_decide (i < j) then (l +ₗ i) ↦ v2 ∗ (l +ₗ j) ↦ v1
      else (l +ₗ i) ↦ v1 ∗ (l +ₗ j) ↦ v2) 
  }}}.
```
