module

public import OAI.NumberTheory.Langlands.LatticeModifications.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsNeutral
public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Arithmetic
import OAI.NumberTheory.Langlands.LatticeModifications.Mass
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-! # Charge, determinant, and neutrality -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ∞}
    {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {A B : CommAlgCat.{0} k}
variable [Fintype E]

section
variable {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] (a : E → ℤ)

private def weight (L : Lats p n E K) : ℤ := ∑ e, a e * (L e).mass

private lemma diff {s : Step n E} {L M : Lats p n E K} (h : Lats.Edge s L M) :
    weight a M - weight a L = a s.factor * s.charge := by
  rw [weight, weight, ← Finset.sum_sub_distrib, Finset.sum_eq_single s.factor]
  · rw [← mul_sub]
    congr 1
    cases hs : s.down
    · rw [(h.up hs).mass]; simp [Step.charge, hs]
    · rw [← neg_sub, (h.down hs).mass]; simp [Step.charge, hs]
  · exact fun e _ he => by rw [h.inactive e he, sub_self]
  · simp

private lemma total (c : Chain p w K) :
    weight a c.tgt - weight a c.src = Step.chargeSum w a := by
  induction w with
  | nil => rw [c.tgt_nil, sub_self]; rfl
  | cons s w ih =>
    let c' : Chain p ([s] ++ w) K := c
    have h := diff a c'.left.edge_single
    have g := ih c'.right
    change weight a c'.left.tgt - weight a c.src = _ at h
    change weight a c.tgt - weight a c'.left.tgt = _ at g
    change _ = a s.factor * s.charge + Step.chargeSum w a
    omega

end

public section

namespace Orbits

variable {K : Type} [Field K] [CharP K p] [IsAlgClosed K] [Algebra k K]
  {x : uAtlas.std p k σ w l (CommAlgCat.of k K)} {b : Gauge n E (Laurent p K)}

lemma Represents.charge (h : Represents x b) (a : E → ℤ) :
    (∑ e, a e * detOrd (b⁻¹ e)) = Step.chargeSum w a := by
  obtain ⟨c, hc⟩ := Chain.pt_bijective.2 x.val.1.path
  have hs : c.src = Lats.std p n E K :=
    Lats.pt_bijective.1 (by rw [← Chain.pt_src, hc, std_src, Lats.pt_std])
  have ht : c.tgt = Lats.ofFrame (inGhost b) :=
    Lats.pt_bijective.1 (by rw [← Chain.pt_tgt, hc, h.tgt, Lats.ofFrame_eq])
  rw [← _root_.OAI.NumberTheory.Langlands.LatticeModifications.total a c, hs, ht]
  change _ = weight a (Lats.ofFrame (inGhost b)) - ∑ e, a e * (Lat.std p n K).mass
  simp only [Lat.mass_std, mul_zero, Finset.sum_const_zero, sub_zero]
  refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
  rw [Pi.inv_apply, detOrd_inv, neg_eq_iff_eq_neg, ← WithTop.coe_eq_coe, ← ord_det]
  exact Lat.mass_rat _

lemma Represents.neutral (h : Represents x b) (A : Arithmetic p n σ)
    {q : Slopes n E} (hq : HasSlopes σ b⁻¹ q) :
    Balanced q ↔ Neutral σ w := by
  simp only [(A.classification _).balanced hq, h.charge, Neutral]

end Orbits
end
end OAI.NumberTheory.Langlands.LatticeModifications
