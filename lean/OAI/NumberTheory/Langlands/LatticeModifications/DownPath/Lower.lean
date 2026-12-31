module

public import OAI.NumberTheory.Langlands.LatticeModifications.DownPath.Pin
import OAI.NumberTheory.Langlands.IsBC.LiftEquiv
import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis

/-!
# Lowering a return ratio

If the endpoint residue map is divisible by a regular parameter, then modulo that
parameter its ratio is flag-lowering. Here is a valuative-style criterion.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.DownPath

variable {R B V : Type} [CommRing R] [CommRing B] [AddCommGroup V] [Module R V]
  {m : ℕ} {z : R} {π : R →+* B} {r : Fin m → ℕ} {X : Fin (m+1) → Submodule R V}
  (H : Leg z π) (e : R)
  {P : Type} [AddCommGroup P] [Module B P]

private lemma cancel {a : B} (h : IsRegular a) {n : ℕ} (hp : HasRank B P n) {x y : P}
    (he : a • x = a • y) : x = y := by
  obtain ⟨k,v,d,hd⟩ := hp.toFiniteProjective.exists_dual_basis
  rw [← hd x,← hd y]
  exact Finset.sum_congr rfl fun i _ => by
    have hy := congrArg (d i) he
    rw [map_smul,map_smul] at hy
    rw [h.left hy]

include H

lemma saturated (h : DownPath z π r X) (he : IsRegular (π e))
    (x) (hx : x ∈ X 0) (i) (hi : e • x ∈ X i) : x ∈ X i := by
  induction i using Fin.induction with
  | zero => exact hx
  | succ i ih =>
    let w : X i.castSucc := ⟨x,ih ((h i).le hi)⟩
    apply (stepQuot_eq_zero H (h i).smul_mem w).mp
    apply cancel he (h i).hasRank
    rw [← map_smulₛₗ,smul_zero]
    exact (stepQuot_eq_zero H (h i).smul_mem _).mpr hi

lemma lower (h : DownPath z π r X) (he : IsRegular (π e))
    (hr : HasRank R (X 0) (∑ i, r i)) {q : X 0 →ₛₗ[π] P} (hq : IsBC q)
    (t : X (Fin.last m) → P)
    (ht : ∀ w, π e • t w = q ⟨w,h.anti (Fin.zero_le _) w.2⟩)
    (i : Fin m) (x) (hx : x ∈ X i.castSucc) :
    ∃ y : X 0, y.val ∈ X i.succ ∧
      ∃ w : X (Fin.last _), (w : V) = z • x + e • y.val ∧ t w = q y := by
  have hx' := h.anti (Fin.zero_le _) hx
  obtain ⟨y,hy,hy'⟩ := h.pin H e hr (fun u hu => by
    let u' : X 0 := ⟨u,h.anti (Fin.zero_le _) hu⟩
    obtain ⟨a,ha⟩ := hq.surjective_of_ringHom H.surjective (t ⟨u,hu⟩)
    obtain ⟨b,hb⟩ := (H.change_eq_zero (u'-e • a)).mp (by
      have g : q (u'-e • a) = 0 := by rw [map_sub,map_smulₛₗ,ha,ht]; exact sub_self _
      rw [← hq.lift_apply,g,map_zero])
    exact ⟨a,a.2,b,b.2,congrArg Subtype.val (sub_eq_iff_eq_add'.mp hb.symm)⟩) x hx'
  refine ⟨⟨y,hy⟩,h.saturated H e he y hy _ ?_,⟨_,hy'⟩,rfl,cancel he (hr.baseChange hq) ?_⟩
  · rw [← add_sub_cancel_left (z • x) (e • y)]
    exact sub_mem (h.anti (Fin.le_last _) hy') ((h i).smul_mem hx)
  · rw [ht]
    change q (z • ⟨x,hx'⟩ + e • ⟨y,hy⟩) = _
    rw [map_add,map_smulₛₗ,map_smulₛₗ,H.zero,zero_smul,zero_add]

end OAI.NumberTheory.Langlands.LatticeModifications.DownPath
