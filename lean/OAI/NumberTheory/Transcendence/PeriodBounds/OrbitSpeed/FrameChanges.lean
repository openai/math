module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.StableDomains
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.VaryingFrames

/-!
# Reframing and turning

Orbit bills are related whenever two samples are identified up
to frame change. This gives especially:

* transport by conjugation (`Formula.bill_wire`);
* reversal of the pair with complex conjugation;
* a scaling law.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open SurfaceEnergy Filter MeasureTheory
open scoped Topology Cabin Matrix.Norms.Frobenius ComplexConjugate

variable [Digit] {A : Arena} {t : Therm}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "F" => Matrix ι ι ℂ

lemma OrbitLip.wire [A.FlagInterpolation] [A.Fold] [Cabin]
    {x : ComplexState A t ι} (h : OrbitLip x)
    {g : F} (hg : g.det ≠ 0) : OrbitLip (x.wire g) := by
  obtain ⟨K,s,hs,hl⟩ := orbit_local.mp h hg
  have hs : s ∈ 𝓝 g := (nhdsWithin_eq_nhds.mpr (vet_thick hg)).ge hs
  refine ⟨K*‖g‖, by positivity, fun ε he => ?_⟩
  have t : Tendsto (· * g) (𝓝 1) (𝓝 g) := by simpa using (continuous_id'.tendsto (1:F)).mul_const g
  filter_upwards [t hs, vet_thick vet_one] with a ha ag
  rw [← StateSpace.wire_mul ag hg]
  calc
    _ ≤ K * dist (a*g) g := hl.dist_le_mul _ ha _ (mem_of_mem_nhds hs)
    _ ≤ K * (‖g‖ * ‖a-1‖) := by
      gcongr
      simpa [dist_eq_norm, mul_comm ‖g‖, sub_mul] using norm_mul_le (a-1) g
    _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith

variable [Cabin] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}]
  [A.FlagInterpolation] [A.Fold]

variable {B : Form (ComplexState A t ι)}

lemma Formula.bill_reel
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : ComplexState A t ι} {S} {pr : Matrix ι ι ℂ →L[ℝ] E} {D D'}
    (Mx : Formula S pr x B D) (My : Formula S pr y B D')
    (hB : Appraisal B)
    {g L k M} (dg : Dot S g L) (dk : Dot S k M)
    {i : Matrix (ι × Bool) (ι × Bool) ℝ} (hi : i.det ≠ 0)
    (e : ∀ᶠ z in 𝓝 (0 : ℂ), y.wire (k z) = (x.wire (g z)).act i) :
    D'.bill (pr (M 1)) (pr (M Complex.I)) = D.bill (pr (L 1)) (pr (L Complex.I)) := by
  obtain ⟨u,hu,m⟩ := dg.smooth.contDiffOn (m := 1) le_top (by simp)
  obtain ⟨s,sub,o,r⟩ := mem_nhds_iff.mp (inter_mem hu (inter_mem dg.ok e))
  have f := (Mx.density o _ (m.mono (fun _ h => (sub h).1)) (fun _ h => (sub h).2.1)).1
  have w : MeshCosts.Match B B (fun z => x.wire (g z)) (fun z => y.wire (k z)) s :=
    fun _ hz => ⟨StateSpace.act i,StateSpace.isometry_act hi,hB.symmetry i hi,
      (o.eventually_mem hz).mono fun _ h => (sub h).2.2⟩
  exact tendsto_nhds_unique ((OrbitDensityFormula.pin My.bill dk).congr' ((w.cost hB.valid.toLocal o f).filter_mono
    (pin_le_ae o r))) (OrbitDensityFormula.pin Mx.bill dg)

lemma Formula.bill_wire
    {x y : ComplexState A t ι} {D D'}
    (Mx : Formula general glCoord x B D) (My : Formula general glCoord y B D')
    (hB : Appraisal B)
    {g : F} (hg : g.det ≠ 0) (e : x.wire g = y)
    {a b a' b' : F} (ha : SemiconjBy g a a') (hb : SemiconjBy g b b') :
    D'.bill a' b' = D.bill a b := by
  let dg := Dot.gl (plane a b)
  let dk := Dot.gl (plane a' b')
  have h := Mx.bill_reel My hB dg dk (vet_lever hg)
  change _ → D'.bill (plane a' b' 1) (plane a' b' Complex.I) =
    D.bill (plane a b 1) (plane a b Complex.I) at h
  rw [plane_one,plane_one,plane_I,plane_I] at h
  apply h
  filter_upwards [dg.ok,dk.ok] with z hz kz
  have s : SemiconjBy g (1 + plane a b z) (1 + plane a' b' z) :=
    (SemiconjBy.one_right g).add_right ((ha.smul_right _).add_right (hb.smul_right _))
  rw [← e, ← StateSpace.wire_mul kz hg, ← wire_act, ← StateSpace.wire_mul hg hz]
  exact congrArg (fun a => x.wire a) s.eq.symm

end

def steer (r : ℝ) := split (Real.exp (-r)) 1

omit [Digit] in
lemma vet_steer (r : ℝ) : (steer r).det ≠ 0 := vet_split (by simp) (by simp)

omit [Digit] in
lemma steer_l (r α γ : ℝ) (z : ℂ) :
    SemiconjBy (steer r) (l (Real.exp r * α) (Real.exp (-r) * γ) z) (l α γ z) := by
  simp [SemiconjBy,steer,split_eq,l_eq,two_mul,two_inj]
  constructor
  · rw [Complex.exp_neg]
    field_simp
  · ring

variable [A.FlagInterpolation] [A.Fold] [Cabin] {a b : ComplexState A t Unit}

lemma steer_pair (a b : ComplexState A t Unit) (r : ℝ) :
    (pair a b).wire (steer r) = pair (a.dial r) b := by
  simpa [steer,StateSpace.dial_zero] using dial_wire a b (-r) 0

lemma Edge.steer (h : Edge a b) (r : ℝ) : Edge (a.dial r) b := by
  refine ⟨StateSpace.Maxwell.dial h.1 _,h.2.1,?_⟩
  rw [← steer_pair]
  exact h.2.2.wire (vet_steer _)

def reverse : Matrix (Bool × Bool) (Bool × Bool) ℝ := lever cross * conjMatrix Bool

omit [Digit] [Cabin] in
lemma vet_reverse : reverse.det ≠ 0 := by
  rw [reverse,Matrix.det_mul]
  exact mul_ne_zero (vet_lever vet_cross) (conjMatrix_det_ne _)

lemma turn_pair (a b : ComplexState A t Unit) {g k : Two} (hg : g.det ≠ 0) (hk : k.det ≠ 0)
    (e : k * cross = cross * tint g) :
    (pair b.conj a.conj).wire k = ((pair a b).wire g).act reverse := by
  have tg : (tint g).det ≠ 0 := by simp [tint_eq,StateSpace.det_map_star,hg]
  rw [← Tape.cross_pair, ← StateSpace.wire_mul hk vet_cross, e,
      StateSpace.wire_mul vet_cross tg, tint_eq, ← StateSpace.conj_pair, ← StateSpace.conj_wire hg, wire_act,
      reverse, StateSpace.act_mul (vet_lever vet_cross) (conjMatrix_det_ne _)]
  rfl

variable [A.Spry] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}]
  {P : PairGauge} (hP : Matches P)
include hP

lemma M_steer (h : Edge a b) (r α γ : ℝ) :
    P.M (a.dial r) b α γ = P.M a b (Real.exp r * α) (Real.exp (-r) * γ) := by
  have k := h.steer r
  obtain ⟨D,M⟩ := formulas.gl h.2.2 tariff
  obtain ⟨D',M'⟩ := formulas.gl k.2.2 tariff
  rw [match_M hP h tariff M.bill, match_M hP k tariff M'.bill]
  exact M.bill_wire M' tariff (vet_steer r) (steer_pair a b r) (steer_l ..) (steer_l ..)

lemma M_turn (h : Edge a b) (α γ : ℝ) :
    P.M b.conj a.conj γ α = P.M a b α γ := by
  have k := domains.edge.turn h
  obtain ⟨D,M⟩ := formulas.gl h.2.2 tariff
  obtain ⟨D',M'⟩ := formulas.gl k.2.2 tariff
  rw [match_M hP h tariff M.bill, match_M hP k tariff M'.bill]
  let d := Dot.gl (lMap α γ)
  let e := Dot.gl (lMap γ α)
  refine M.bill_reel M' tariff d e vet_reverse ?_
  filter_upwards [d.ok,e.ok] with z dz ez
  refine turn_pair a b dz ez ?_
  change (1+l γ α z) * cross = cross * tint (1+l α γ z)
  rw [map_add,map_one,add_mul,mul_add,mul_one,one_mul]
  congr 1
  ext (_|_) (_|_) : 2 <;> simp [tint_eq,l,cross,twoByTwo,Matrix.mul_apply]

lemma H_turn (h : Arc a b) :
    P.H b.conj a.conj = P.H a b := by
  have k := domains.arc.turn h
  obtain ⟨D,M⟩ := formulas.su h.2.2 tariff
  obtain ⟨D',M'⟩ := formulas.su k.2.2 tariff
  rw [match_H hP h tariff M.bill, match_H hP k tariff M'.bill, suProbe, suProbe, read_l, read_l]
  let d := Dot.su (plane (1,0) (Complex.I,0))
  have t := M.bill_reel M' tariff d d vet_reverse (d.ok.mono fun _ ok =>
    turn_pair a b (special_det ok) (special_det ok) (tint_special_cross ok))
  simpa [CyclicCoordinates.read_lift] using t

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
