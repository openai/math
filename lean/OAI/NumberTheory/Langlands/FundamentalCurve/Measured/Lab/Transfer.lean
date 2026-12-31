module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.TileH
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove.Expect

/-!
# Hilbert measurement

At each descendant grade there is a bounded linear map from the root
Hilbert space; also such a map (a contraction) to each measured tile.
Expectations of squared norms agree even on the Hilbert completions,
transferring mixed linear inequalities.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Lab

open CategoryTheory Forms Trop

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k} {G : Type} (L : Lab R G)

/-- Induced quadratic height at a grade. -/
abbrev q (g) := (L.a g).q (R := R)

/-- Root physical Hilbert space. -/
abbrev H := (L.q L.rt).H

/-- Descent to a grade (assuming reachable). -/
def descend (g) : L.H →L[ℂ] (L.q g).H :=
  (L.q L.rt).send (L.q g) (𝟙 _)

@[simp] lemma descend_rt (x) : L.descend L.rt x = x := RatPSD.send_id x

variable [Points.HeightAPI k]

lemma cost_q (p) : L.S.Cost L.rt (fun g => L.q g p) := by
  obtain ⟨D,hD⟩ := Phi.exists_lift L.many.isFlatRing p
  unfold q
  simp_rw [fun g => (L.a g).q_lift L.many hD]
  obtain ⟨d,hd,u,h,e⟩ := hD
  have hp : 0 < (2 * (d:ℚ)^2) := by positivity
  let X := System.of_tuple k u h.spans
  have he : D = (2 * (d:ℚ)^2)⁻¹ • X.term := by
    unfold X
    rw [System.term_of_tuple]
    unfold BillAtom.Coord.term at e
    rw [e,inv_smul_smul₀ hp.ne']
  simp_rw [he, map_smul, Rat.smul_def]
  exact (L.cost X).smul (by positivity)

lemma sends {g} (r : L.S.Reach L.rt g) : (L.q L.rt).Sends (L.q g) (𝟙 _) := by
  obtain ⟨c,_,hc⟩ := r.factor
  exact ⟨c,fun p => by rw [Phi.map_id]; exact hc (L.cost_q p)⟩

lemma descend_of {g} (r : L.S.Reach L.rt g) (p) :
    L.descend g ((L.q L.rt).of p) = (L.q g).of p := by
  rw [descend,(L.sends r).of,Phi.map_id]

lemma cost_descend (x : L.H) : L.S.Cost L.rt (fun g => ‖L.descend g x‖^2) := by
  induction x using (L.q L.rt).denseRange_of.induction_on with
  | hp => exact L.S.energy_closed L.rt (fun g => (L.descend g).restrictScalars ℝ)
  | ih p => exact (L.cost_q p).congr (fun _ r => by rw [L.descend_of r,RatPSD.norm_of_sq])

namespace Measurement

variable {L} (M : L.Measurement)

/-- Transfer from root to a tile. -/
def hear (s) : L.H →L[ℂ] M.T.H s :=
  (L.q L.rt).send (M.T.q s) (M.A.inc s)

omit [Points k] [Points.HeightAPI k] in
lemma price_expect (s D) :
    (M.m.read s).Expect (fun g => L.a g D) (M.T.val s (M.A.sendT s D)) :=
  ⟨L.valid D,(M.price s D).symm⟩

variable [Uncountable k]

lemma q_expect (s p) :
    (M.m.read s).Expect (fun g => L.q g p)
      (M.T.q s (Phi.map (M.A.inc s) p)) := by
  obtain ⟨D,h⟩ := Phi.exists_lift L.many.isFlatRing p
  unfold q TilePrices.q
  simp_rw [Price.q_lift _ L.many h, Price.q_lift _ (M.A.many _) (h.map _)]
  exact M.price_expect s D

lemma sends (s) : (L.q L.rt).Sends (M.T.q s) (M.A.inc s) := by
  refine ⟨1, fun p => ?_⟩
  rw [one_mul,← (M.q_expect s p).2]
  exact (M.m.read s).bound (L.cost_q p)

lemma hear_of (s p) :
    M.hear s ((L.q L.rt).of p) = (M.T.q s).of (Phi.map (M.A.inc s) p) :=
  (M.sends s).of p

lemma res_hear {s t} (h : t ≤ s) (x) :
    M.T.res h (M.hear s x) = M.hear t x := by
  unfold TilePrices.res hear
  rw [← (M.sends s).send_comp (M.T.sends h), M.A.natural]

lemma hear_expect (s) (x : L.H) :
    (M.m.read s).Expect (fun g => ‖L.descend g x‖^2) (‖M.hear s x‖^2) := by
  refine ⟨(L.cost_descend x).valid,?_⟩
  induction x using (L.q L.rt).denseRange_of.induction_on with
  | hp =>
    exact isClosed_eq
      ((M.m.read s).continuous_energy
        (fun g => (L.descend g).restrictScalars ℝ) L.cost_descend)
      (by fun_prop)
  | ih p =>
    rw [M.hear_of,RatPSD.norm_of_sq]
    exact ((M.q_expect s p).congr (fun _ r => by rw [L.descend_of r,RatPSD.norm_of_sq])).2

lemma hear_le (s x) : ‖M.hear s x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← (M.hear_expect s x).2]
  simpa using (M.m.read s).bound (L.cost_descend x)

lemma reflect {ι : Type} (z : Finset ι) (x : ι → L.H) (w : ι → ℝ) (c : ℝ)
    (h : ∀ g, L.S.Reach L.rt g → c ≤ ∑ i ∈ z, w i * ‖L.descend g (x i)‖^2) :
    c ≤ ∑ i ∈ z, w i * ‖M.hear ⊤ (x i)‖^2 := by
  rw [← one_mul c, ← M.m.P.mass_top]
  exact (M.m.expect_const ⊤ c).mono (.sum (fun i _ => (M.hear_expect ⊤ (x i)).mul _)) h

lemma hear_act [RatPSD.StepAction] (s) (h : (L.q L.rt).IsLCQ) (c x) :
    M.hear s (h.action c x) = M.T.act (M.A.inc s) c.val (M.hear s x) :=
  RatPSD.IsLCQ.action_map _ h (M.T.isLCQ s) (M.hear_of s) c x

end Measurement
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Lab
