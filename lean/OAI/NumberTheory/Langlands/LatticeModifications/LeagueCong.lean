module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.League
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint.SignTrace
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Read
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler

/-!
# Congruence of payroll
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab Collapse CategoryTheory _root_.Filter Topology

private theorem Desk.vertical_kills {P : Desk} {a χ : P.Poly}
    (j : ∀ e, Euler.diff (P.deriv (P.v e)) χ = 0)
    (i : a ∈ P.vertical) : Euler.diff a χ = 0 := by
  rw [vertical, Ideal.span] at i
  induction i using Submodule.span_induction with
  | mem y hy => obtain ⟨e,rfl⟩ := hy; exact j e
  | zero => simp
  | add a b _ _ u v => simp [u,v]
  | smul z y _ u =>
      change Euler.diff (z * y) _ = _
      rw [Euler.diff_mul,u,map_zero]

variable {σ : Type} {L : Lab σ} {d : Direction L} {dim : ℕ}
    {s t : d.desk.Script} {a : d.desk.Poly}

private theorem defect {R : Register d} {K} (v : R.Valid dim K)
    (h : d.desk.Sound s) (k : d.desk.Sound t)
    (b : d.desk.Blend s t 1 (d.desk.whole a))
    (X : R.home.C.Obj) :
    R.pay s X = R.pay t X + Venue.symbol a (R.home.P.χ X) := by
  rw [Register.pay, v.laws.blend h k (d.desk.sound_whole a) (v.reads h)
    (v.reads k) (v.laws.whole a) b X (v.top X),one_smul,map_add]
  rfl

namespace Till.League

variable {I : Type} {U : UFrame I} {T : I → Till d} (v : League U T dim)
    [BookLaw] [Price.InitialAPI]
include v

public theorem payroll_cong (h : d.Eligible s) (k : d.Eligible t) (c : d.desk.Cong s t)
    {X : (merger U T).C.Obj}
    (j : ∀ e, Euler.diff (d.desk.deriv (d.desk.v e)) ((merger U T).P.χ X) = 0) :
    payroll U T s X = payroll U T t X := by
  obtain ⟨a,i,b⟩ := c
  have z : Venue.symbol a ((merger U T).P.χ X) = 0 := by
    change MvPolynomial.eval _ (Euler.diff a _) = _
    rw [Desk.vertical_kills j i,map_zero]
  rw [← add_zero (payroll U T t X), ← z]
  have w := v.crew.stock.inPrint
  obtain ⟨x,⟨e⟩⟩ := w.valid.exists_rep X
  rw [← (v.through h).isCharge.iso e,← (v.through k).isCharge.iso e,← w.bench.χ_iso e]
  have r := w.writer (a := Venue.symbol a) (f := fun _ => Venue.symbol a)
    (fun _ => tendsto_const_nhds) x
  refine tendsto_nhds_unique (v.tendsto h x) (((v.tendsto k x).add r).congr' ?_)
  filter_upwards [v.valid] with l p
  change _ + (1 : ℝ) • Venue.promote (.id _) _ _ = _
  rw [one_smul,Venue.promote_id]
  exact (defect p.register h.sound k.sound b _).symm

end Till.League
end OAI.NumberTheory.Langlands.LatticeModifications
