module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Trades
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Voice
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funding

/-!
# An extension principle

From uniform funds and dense authorization, extend along weights.
Use bare hearing availability on the X slot (e.g. given by Trades);
no Maker or Y reading hypotheses are built in.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open ArithmeticIntersections Arith Supply Solo Pair Illum DG
open scoped Ac

set_option autoImplicit false

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private lemma continuous_ball (f : Z →ₗ[ℂ] ℂ)
    (M : ℝ) (h : ∀ w, ‖w‖ ≤ 1 → ‖f w‖ ≤ M) : Continuous f := by
  refine AddMonoidHomClass.continuous_of_bound f M fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have le : ‖(‖x‖ : ℂ)⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx',
      inv_mul_cancel₀ hx'.ne']
  have b := h _ le
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx',
    inv_mul_le_iff₀ hx', mul_comm] at b
  exact b

namespace Station

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} [Reamp.{0}] [Serre.Available.{0}] [VelocityKit.{0}] [Db.Law]
  [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]
  {I : Type} {U : UFrame I} {H : Plaza.Station W U}
  {D : Daylight S} {r : Wall.Reservoir}
  {c : Seal.Mode} {e : H.spool}

/-- Extend pairing-continuously on the X side from unit-ball funds and
dense Loft authorization. -/
theorem sustaining [Abbey W]
    (h : H.Site D r) (y : H.Y c e) (x : H.X c e)
    (can : LitVenue x)
    {d : Pair.Deal y.hall x.hall (Anchor.Plaque S)}
    (plays : d.Plays H.bank)
    {D' : ℕ} (bench : (H.p.chapel H.F H.i c).P.Bench D')
    (T : Z →ₗ[ℂ] (x.hall.cat → ℂ))
    {z} (hz : z ∈ H.F.cone.tube) {M : ℝ}
    (hfees : ∀ w, ‖w‖ ≤ 1 → (H.p.chapel H.F H.i c).Funds z M (T w))
    (dense : (Submodule.span ℂ {w | H.p.Laud H.F H.i c (T w)}).topologicalClosure = ⊤)
    {ψ} (lit : Deal.Lit H.bank y.hall ψ) (Ω : Anchor.Plaque S) :
    (∀ w, Deal.Lit H.bank x.hall (T w)) ∧
      Continuous (fun w => d.color H.bank Ω ψ (T w)) := by
  have hM : 0 < max M 1 := lt_max_of_lt_right one_pos
  have funds := fun w le => (hfees w le).mono bench
    (H.F.cone.tube_subset_ctube hz) (le_max_left M 1)
  obtain ⟨z',hz',ι,fin,dims,p,band,b,fit,good⟩ := can
  let k := x.setup.booth band b (x.O.venue.P.price z')
  have approved (w) : Protection H.bank k (T w) := by
    have count := Abbey.sing h.viable h.attained h.ci H.nonemptyX h.fitsX T hz hM funds
      (w := w) (dense.ge Submodule.mem_top)
    exact count x.finder x.mount x.isOpen x.lens hz' fit
  constructor
  · intro w
    obtain ⟨C,pos,bound⟩ := (approved w).cap
    exact ⟨k,good,_,(approved w).pay pos bound⟩
  obtain ⟨L,pos,budget⟩ := Abbey.budget (c := c) h.viable h.attained h.ci
    H.nonemptyX h.fitsX T hz hM funds hz'
  have cap (w : Z) (le : ‖w‖ ≤ 1) (i) : ‖T w i‖ ≤ L * k.price.mass i := by
    have h := budget w le i
    erw [bench.fare_eq hz',Price.fare_m] at h
    exact h
  obtain ⟨_,g,_,q⟩ := lit
  exact continuous_ball ((d.color H.bank Ω ψ).comp T) _ fun w le =>
    plays.accounts.bound g good q ((approved w).pay pos (cap w le)) Ω

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
