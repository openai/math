module

public import OAI.NumberTheory.ShaFiniteness.Jets.Transfer

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Jet Divisor Classical
open scoped Matrix

structure Patch (E : Geo) (K : Amb) (d : ℕ) [NeZero d] (a : ℕ) (P b c : Pt) where
  v : FF E
  based : v.Based K
  unit0 : UnitGrid d 0 v
  unitP : UnitGrid d P v
  corrected : ∃ T, v.Fits (a • (fiber d (-c) - fiber d (-b)) + fiber d T)

namespace Patch

variable {E : Geo} {K : Amb} {d a : ℕ} [NeZero d] {P b c : Pt}

private lemma invariant_fiber {R : Pt} (h : R ∈ Defined E K) {s} (hs : Fixes s K) (Q) :
    fiber d R (E.auto s Q) = fiber d R Q := by
  rw [fiber_apply, fiber_apply, atom_apply, atom_apply, ← map_nsmul]
  have : E.auto s (d • Q) = R ↔ d • Q = R := calc
    _ ↔ E.auto s (d • Q) = E.auto s R := by rw [h s hs]
    _ ↔ _ := (E.auto s).injective.eq_iff
  simp only [this]


private lemma fresh (hc : c ∈ Defined E K) (ho : addOrderOf c = 15) (x y z w : Pt) :
    ∃ S ∈ Defined E K, x ≠ S ∧ y ≠ S ∧ z ≠ S ∧ w ≠ S := by
  let t : Finset Pt := {x,y,z,w}
  have hs : t.card ≤ 4 := by
    dsimp [t]
    exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ
      ((Finset.card_insert_le ..).trans (Nat.succ_le_succ (by
        simpa using Finset.card_insert_le z ({w} : Finset Pt)))))
  have hl : t.card < ((Finset.range 15).image (fun i => i • c)).card := by
    rw [Finset.card_image_iff.mpr, Finset.card_range]
    · omega
    intro i hi j hj he
    rw [nsmul_eq_nsmul_iff_modEq, ho] at he
    exact he.eq_of_lt_of_lt (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  obtain ⟨S,hS,k⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hS
  simp [t] at k
  exact ⟨_, nsmul_mem hc i, Ne.symm k.1, Ne.symm k.2.1, Ne.symm k.2.2.1, Ne.symm k.2.2.2⟩

theorem exists_patch (a : ℕ) (hb : b ∈ Defined E K) (hc : c ∈ Defined E K)
    (ho : addOrderOf c = 15)
    (hb0 : b ≠ 0) (hbP : b + d • P ≠ 0) (hcP : c + d • P ≠ 0) :
    Nonempty (Patch E K d a P b c) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at ho
  let h := a • (c - b)
  obtain ⟨S,hS,hS0,hSP,hT0,hTP⟩ := fresh hc ho 0 (d • P) (0 - h) (d • P - h)
  let T := S + h
  have hT : T ∈ Defined E K := add_mem hS (nsmul_mem (sub_mem hc hb) a)
  rw [Ne, sub_eq_iff_eq_add] at hT0 hTP
  let D := -(a • (fiber d (-c) - fiber d (-b)) + fiber d T) + fiber d S
  have hd : degree D = 0 := by simp [D]
  have he : abelSum D = 0 := by
    simp only [D, map_add, map_neg, map_nsmul, map_sub, abel_fiber d E]
    rw [show T = S + a • (c-b) from rfl, smul_add, smul_comm d a]
    simp only [smul_sub, smul_neg]
    abel
  have hz (Q) (hn : d • Q = 0 ∨ d • Q = d • P) : D Q = 0 := by
    simp only [D, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply,
      Finsupp.sub_apply, fiber_apply]
    rcases hn with hn | hn
    · rw [hn, atom_ne hS0, atom_ne hT0]
      rw [atom_ne (Ne.symm (neg_ne_zero.mpr hc0)), atom_ne (Ne.symm (neg_ne_zero.mpr hb0))]
      simp
    · rw [hn, atom_ne hSP, atom_ne hTP]
      rw [atom_ne (Ne.symm (mt neg_eq_iff_add_eq_zero.mp hcP)),
          atom_ne (Ne.symm (mt neg_eq_iff_add_eq_zero.mp hbP))]
      simp
  have hz0 := hz 0 (Or.inl (smul_zero _))
  obtain ⟨v,hv,hv0⟩ := normalized_exists E hd he hz0
  refine ⟨⟨v, ?_, fun t => (hv _).congr (hz _ (Or.inl (by simp [t.val_killed]))),
    fun t => (hv _).congr (hz _ (Or.inr (by rw [smul_add, t.val_killed, add_zero]))),
    T, hv.fits.mono ?_⟩⟩
  · intro s hs
    refine (hv.normalized ?_ hz0 ?_).symm
    · intro Q
      obtain ⟨Q,rfl⟩ := (E.auto s).surjective Q
      have hD : D (E.auto s Q) = D Q := by
        simp only [D, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply,
          Finsupp.sub_apply, invariant_fiber (neg_mem hb) hs, invariant_fiber (neg_mem hc) hs,
          invariant_fiber hS hs, invariant_fiber hT hs]
      rw [jump_galois, hD]
      exact hv Q
    · simpa [hv0] using (eval_galois s v 0).symm
  · rw [show -D = _ from neg_add_rev .., neg_neg]
    exact add_le_of_nonpos_left (neg_nonpos.mpr (fiber_nonneg d S))

variable {R : Type*} [CommRing R] [Algebra ℂ R]
variable (p : Patch E K d a P b c)

def left (A : Read E P R) (j : ℕ) := A.mult d j (p.v⁻¹ ^ (j/a))

def right (R : Type*) [CommRing R] [Algebra ℂ R] (j : ℕ) :=
  (Read.constantAt E 0 R).mult d j (p.v ^ (j/a))

omit [NeZero d] in
lemma unit_pow {Q} {f : FF E} (h : UnitGrid d Q f) (n : ℕ) :
    UnitGrid d Q (f ^ n) := fun t => ((h t).pow n).congr (mul_zero _)

lemma left_unit (A : Read E P R) (j) : IsUnit (p.left A j) :=
  Read.mult_unit _ (unit_pow p.unitP.inv _)

lemma right_unit (j) : IsUnit (p.right R j) :=
  Read.mult_unit _ (unit_pow p.unit0 _)

lemma compare {j} (hj : a ∣ j) (H G : Packet E d j)
    (h : H.Clear P) (h' : G.Clear P) (hb : H.b = b) (hc : G.b = c)
    (A : Read E P R) :
    Thin (j/a * d^2)
      (H.transfer A - p.left A j * G.transfer A * p.right R j) := by
  obtain ⟨T,hT⟩ := p.corrected
  let D := (j/a) • fiber d T
  have hD : (degree D).toNat = j/a * d^2 := by simp [D]; norm_cast
  rw [← hD, left, inv_pow]
  exact H.move_poles G h h' A
    (nsmul_nonneg (fiber_nonneg d T) _)
    (by simpa only [Packet.poles, D, hb, hc, smul_add, smul_smul, Nat.div_mul_cancel hj,
          smul_sub] using hT.pow (j/a))
    (unit_pow p.unit0 _).regular (unit_pow p.unitP _)

end OAI.NumberTheory.ShaFiniteness.Jets.Patch
