From iris.base_logic.lib Require Export invariants token.
From iris.heap_lang Require Import lang proofmode notation par.
From iris.base_logic.lib Require Export invariants.
From iris.heap_lang Require Import lang proofmode notation.
From iris.base_logic Require Import iprop.
From iris.proofmode Require Import proofmode.


Section Definitions.

(* [pow2 n]  computes 2^n of n. *)
Definition pow2 : val :=
  rec: "pow2" "n" :=
    if: "n" = #0 then #1
    else #2 * ("pow2" ("n" - #1)).

(** [swap a i j] swaps a[i] and a[j]. *)
Definition swap : val :=
  λ: "a" "i" "j",
    let: "tmp" := !("a" +ₗ "i") in
    "a" +ₗ "i" <- !("a" +ₗ "j");;
    "a" +ₗ "j" <- "tmp".

(* Bit-reversal of a value *)
Definition bit_rev_val : val :=
  rec: "f" "n" "i" :=
    if: "n" = #0 then #0
    else
      let: "lo" := "i" `rem` #2 in
      let: "hi" := "f" ("n" - #1) ("i" `quot` #2) in
      "lo" * (pow2 ("n" - #1)) + "hi".

End Definitions.


Section Specs_and_Proofs.

Context `{!heapGS Σ}.

(* pow2 *)
Lemma pow2_spec (n : nat) :
  {{{ True }}} 
    pow2 #n 
  {{{ RET #(2 ^ n); True }}}.
Proof.
  induction n as [|n IH]; iIntros (Φ) "_ HΦ".
  - wp_rec. 
    wp_pures. 
    iApply "HΦ". 
    done.
  - wp_rec. 
    wp_pures.

    replace (Z.of_nat (S n) - 1)%Z with (Z.of_nat n) by lia. 
    wp_bind (pow2 #n).
    iApply (IH (fun v => WP #2 * v {{ v, Φ v }})%I with "[//]").
    iNext.
    iIntros "_".
    wp_pures.
    iModIntro.
    
    replace (2 * 2 ^ n)%Z with (2 ^ (S n))%Z.
    + iApply "HΦ". done.
    + rewrite <- Z.pow_succ_r.
      rewrite <- Nat2Z.inj_succ. 
      reflexivity.
      lia.
Qed.

(* swap *)
Lemma swap_spec (l : loc) (i j : Z) (v1 v2 : val) :
  i ≠ j →
  {{{ (l +ₗ i) ↦ v1 ∗ (l +ₗ j) ↦ v2 }}}
    swap #l #i #j
  {{{ RET #(); (l +ₗ i) ↦ v2 ∗ (l +ₗ j) ↦ v1 }}}.
Proof.
  iIntros (Hij Φ) "[Hi Hj] HΦ".
  rewrite /swap.
  wp_pures.
  wp_load.
  wp_load.
  wp_store.
  wp_store.
  iApply "HΦ".
  iFrame.
  done.
Qed.

(* bit_rev_val *)

(*  Could not find a dynamic way to compute bit reversals
    so have to do manual induction  *)
Fixpoint bit_rev (n : nat) (i : nat) : nat :=
  match n with
  | 0 => 0
  | S n' => (i mod 2) * 2^n' + bit_rev n' (i / 2)
  end.

Lemma bit_rev_val_spec (n : nat)  (i : nat) :
  {{{ True }}}
    bit_rev_val #n #i
  {{{ RET #(bit_rev n i); True }}}.
Proof.
  iIntros (Φ) "_ HΦ".
  iInduction n as [|n'] "IH" forall (i Φ).
  - wp_rec. 
    wp_pures. 
    iApply "HΦ". 
    done.
  - wp_rec. 
    wp_pures.
    replace (Z.of_nat (S n') - 1)%Z with (Z.of_nat n') by lia.
    rewrite (Z.quot_div_nonneg (Z.of_nat i) 2).
    -- replace (Z.of_nat i / 2)%Z with (Z.of_nat (i / 2)).
      --- wp_bind (bit_rev_val _ _).
        iApply "IH".
        iNext. 
        iIntros "_".
        wp_pures.
        replace (Z.of_nat (S n') - 1)%Z with (Z.of_nat n') by lia.
        wp_bind (pow2 _).
        iApply (pow2_spec with "[//]").
        iNext. 
        iIntros "_".
        wp_pures.
        replace (Nat.divmod i 1 0 1).1 with (i / 2).
        ---- rewrite Z.rem_mod_nonneg.
          ----- rewrite Nat2Z.inj_add.
                rewrite Nat2Z.inj_mul.
                rewrite Nat2Z.inj_pow.
                rewrite Nat2Z.inj_mod.
                fold (bit_rev n' (i / 2)). 
                iApply "HΦ".
                done.
(* Down here are just simple closing of arised goals introduced with `rewrite` *)
          ----- lia.
          ----- lia.
        ---- reflexivity. 
      --- rewrite Nat2Z.inj_div. reflexivity.
    -- lia. 
    -- lia.
Qed.

End Specs_and_Proofs.

Section Bit_Reversal_Invariants.

(** [bit_rev_perm_worker a n i] bit-rev executed by the i-th thread. *)
Definition bit_rev_perm_worker: val :=
  λ: "a" "n" "i",
    let: "j" := bit_rev_val "n" "i" in
    if: "i" < "j"
    then swap "a" "i" "j"
    else #().

(* 
  Note that based on its definition, one simple invariant we can have is:
    if i < bit_rev(i) then we swap(a[i], a[bit_rev(i)])
    else we do nothing. 
*)

Context `{!heapGS Σ}.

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
Proof.
  iIntros (j Hij Φ) "[Hi Hj] HΦ".
  rewrite /bit_rev_perm_worker.
  wp_pures.
  wp_bind (bit_rev_val _ _).
  iApply (bit_rev_val_spec with "[//]").
  iNext. 
  iIntros "_".
  wp_pures.
  case_bool_decide.
  - rewrite bool_decide_true. (* Swap case: i < bit_rev(i) *)
    wp_pures.
    + iApply (swap_spec with "[Hi Hj]").
      -- lia.
      -- iFrame. 
      -- iNext.
        iIntros "[Hi Hj]".
        iApply "HΦ".
        iFrame.
    + lia.
  - rewrite bool_decide_false.  (* Do nothing case: i >= bit_rev(i) *)
    + wp_pures.
      iModIntro.
      iApply "HΦ".
      iFrame.
    + lia. 
Qed.

End Bit_Reversal_Invariants.
