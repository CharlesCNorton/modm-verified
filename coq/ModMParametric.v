(** * ModMParametric: Parametric Verification of MOD-m Threshold Circuits

    A general proof that the (1, 1, ..., 1, 1-m) weight pattern computes
    Hamming weight mod m for ANY modulus m >= 2.
*)

Require Import ZArith.
Require Import Lia.

Open Scope Z_scope.

(** Weight at position i for modulus m. *)
Definition weight_at (m : Z) (i : Z) : Z :=
  if Z.eqb (i mod m) 0 then (1 - m) else 1.

(** Cumulative sum of weights from position 1 to k. *)
Fixpoint cumsum (m : Z) (k : nat) : Z :=
  match k with
  | O => 0
  | S k' => cumsum m k' + weight_at m (Z.of_nat k)
  end.

(** Key lemma about weight_at behavior *)
Lemma weight_step (m kz : Z) :
  m >= 2 -> kz >= 0 ->
  kz mod m + weight_at m (kz + 1) = (kz + 1) mod m.
Proof.
  intros Hm Hkz.
  unfold weight_at.
  assert (Hbound: 0 <= kz mod m < m) by (apply Z.mod_pos_bound; lia).
  destruct (Z.eq_dec (kz mod m) (m - 1)) as [Hmax|Hnmax].
  - (* kz mod m = m - 1, so (kz + 1) mod m = 0 *)
    assert (Hkp1: (kz + 1) mod m = 0).
    { rewrite <- Z.add_mod_idemp_l by lia.
      rewrite Hmax. replace (m - 1 + 1) with m by lia.
      apply Z.mod_same. lia. }
    rewrite Hkp1. rewrite Z.eqb_refl.
    rewrite Hmax. lia.
  - (* kz mod m < m - 1, so (kz + 1) mod m = kz mod m + 1 ≠ 0 *)
    assert (Hlt: kz mod m + 1 < m) by lia.
    assert (Hkp1: (kz + 1) mod m = kz mod m + 1).
    { rewrite <- Z.add_mod_idemp_l by lia.
      rewrite Z.mod_small; lia. }
    assert (Hne: (kz + 1) mod m <> 0) by lia.
    (* First handle the if-condition, then rewrite the RHS *)
    destruct ((kz + 1) mod m =? 0) eqn:E.
    + apply Z.eqb_eq in E. lia.
    + rewrite Hkp1. reflexivity.
Qed.

(** Main theorem: cumsum m k = k mod m *)
Theorem cumsum_eq_mod (m : Z) (k : nat) :
  m >= 2 ->
  cumsum m k = (Z.of_nat k) mod m.
Proof.
  intros Hm.
  induction k as [|k' IH].
  - simpl. symmetry. apply Z.mod_0_l. lia.
  - unfold cumsum; fold cumsum. rewrite IH.
    replace (Z.of_nat (S k')) with (Z.of_nat k' + 1) by lia.
    apply weight_step; [assumption | lia].
Qed.

(** Corollaries *)
Corollary cumsum_mod2 : forall k, cumsum 2 k = (Z.of_nat k) mod 2.
Proof. intros. apply cumsum_eq_mod. lia. Qed.

Corollary cumsum_mod3 : forall k, cumsum 3 k = (Z.of_nat k) mod 3.
Proof. intros. apply cumsum_eq_mod. lia. Qed.

Corollary cumsum_mod5 : forall k, cumsum 5 k = (Z.of_nat k) mod 5.
Proof. intros. apply cumsum_eq_mod. lia. Qed.

Corollary cumsum_mod7 : forall k, cumsum 7 k = (Z.of_nat k) mod 7.
Proof. intros. apply cumsum_eq_mod. lia. Qed.

Print Assumptions cumsum_eq_mod.
