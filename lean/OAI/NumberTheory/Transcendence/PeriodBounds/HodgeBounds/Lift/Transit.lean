module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.FrameBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.NegativeSection
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Card
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.MeromorphicDescentProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.ContinuityProof
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.ModeShifts

/-!
# Principal-part passage

Prepare C12 input: turn sections into tender on the compactification
with reset coordinates.
Through norm and change-of-modes bounds; preliminary to leakage.
Credits as throughout, including SchwarzBounds and JetCost.

Updated: route through Customs for the meromorphic section.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open SurfaceMetric SurfaceEnergy SurfaceEnergy.JetCost Filter _root_.Topology TopologicalSpace Matrix
open Real (exp)
open scoped Matrix.Norms.L2Operator Kronecker

variable {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
  {r : Roof p} {x y : r.T}

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit

variable {F : ThermalInput} {L l : ℝ} {d m : F.ι → ℕ+}
  {X : Safe F.C.mood}

-- as JetCost.MetricFlow SpanAt.fare, here via op norm
lemma fare_rate (h : Sized (waters F).thermalScale m) {C : ℝ} (H : ℝ) {f : F.ι → ℝ}
    (bound : ∀ᶠ i in F.b.U, f i ≤ exp (H + C * (m i))) :
    Toll (waters F).thermalScale f (C * broad F m) := by
  let w := (waters F).thermalScale
  have t : Tendsto (fun i => w.temp i * (H + C * (m i))) F.b.U (𝓝 (C * broad F m)) := by
    simpa only [mul_add, zero_mul, zero_add] using!
      ((temp_lim w).mul_const H).add (h.const_mul C)
  intro s hs
  change ∀ᶠ i in F.b.U, f i ≤ exp (s / w.temp i)
  filter_upwards [bound, t.eventually (ge_mem_nhds hs)] with i hi h'
  exact hi.trans (Real.exp_le_exp.mpr ((le_div_iff₀' (w.temp_pos i)).mpr h'))

lemma load_rate {e o : F.ι → ℕ+}
    (hL : 1 ≤ L) (h : Sized (waters F).thermalScale m)
    (he : Sized (waters F).thermalScale e) (ho : Sized (waters F).thermalScale o)
    {A : Rope F e o}
    (bound : ∀ᶠ i in F.b.U, ‖A i‖ ≤ exp (1024*L * (m i))) :
    Load (duty L (broad F m)) A :=
  ⟨he, ho, mul_nonneg (by linarith) h.pos.le,
    Fare.of_toll (fare_rate h 0 (by simpa only [zero_add]))⟩

lemma loosen (h : 1 ≤ L) (n : ℕ) : exp (4*L*n) ≤ exp (1024*L*n) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

lemma ropes (h : Mill F L d m) : Ropework F L d m where
  scale _ hz := by
    constructor
    · refine load_rate h.one h.right h.left h.left ?_
      filter_upwards [hz, h.le] with i zi dm
      exact (stretch_rate h.one dm zi.2).trans (loosen h.one _)
    · refine load_rate h.one h.right h.left h.left ?_
      filter_upwards [hz, h.le] with i zi dm
      exact (stretch_rate h.one dm zi.inv.2).trans (loosen h.one _)
  translate _ hz := by
    constructor
    · refine load_rate h.one h.right h.left h.right ?_
      filter_upwards [hz, h.le] with i zi dm
      exact (translate_rate h.one le_rfl dm zi).trans (loosen h.one _)
    · refine load_rate h.one h.right h.right h.left ?_
      filter_upwards [hz, h.le] with i zi dm
      exact (translate_rate h.one dm le_rfl zi).trans (loosen h.one _)

-- permutation isometry as in Quiver
lemma rotates (ρ : Labels X r) (γ : deck r.b) : Rotates (hands ρ γ) := by
  intro i
  rw [hands, MatrixIso.mat_perm, Equiv.pmat_conjTranspose, Equiv.pmat_mul_symm]

variable [Portage] [Leadline] [Penumbra]

lemma waybill {ρ : Labels X r} {A : Bridge X d} {T : TransferMatrix X.post d m}
    (h : CrossingLog r x y l L ρ A T) :
    Waybill r x y l L ρ A T := by
  obtain ⟨b, u, v, ux, vy, maps⟩ := h.maps
  obtain ⟨H, _, ballast⟩ := (Leadline.water r).ballast b L
  have : Customs := Customs.of_prerequisites
  have ok := Customs.approve h.finite h.twins
  obtain ⟨D, away, _, issue⟩ := ok.issued b.pole
  let δ i := placemark r l x (u i)
  let η i := placemark r l y (v i)
  have per : ∀ᶠ i in F.b.U,
      ∃ (P : Matrix (Fin (d i)) (Fin (d i)) ℂ) (Q : Matrix (Fin (d i)) (Fin (m i)) ℂ),
        ‖P‖ ≤ exp (1024*L * (m i)) ∧ ‖Q‖ ≤ exp (1024*L * (m i)) ∧
        A i = onModes (X i) Q * T i * onModes (X i) P ∧
        ‖A i‖ ≤ exp (2*H + 4096*L * (m i)) ∧
        ‖T i‖ ≤ exp (2*H + 1024*L * (m i)) ∧
        SurfaceEnergy.MeromorphicJets.MovingCenters (r.duo x y l) D (δ i) (η i)
          (fun γ => (hands ρ γ).mat i) (fun γ => (hands ρ γ).mat i) (T i) := by
    filter_upwards [maps, h.mill.le, (ux.prodMk_nhds vy).eventually issue] with i hi dm issue
    obtain ⟨edge, V, _, _, f, g, _, safe, cover, eA, eT⟩ := hi
    have bld := (Leadline.water r).estimate cover.rig edge safe h.scale (ballast edge cover)
      (d i).pos dm
    obtain ⟨P,Q,np,nq,eq⟩ := bld.change
    rw [eA,eT]
    obtain ⟨E, _, _, read⟩ := issue (fun γ => rotates ρ γ i) cover.rig (d i)
    obtain ⟨T', read', ink⟩ := Manifest.checks E (m i)
    refine ⟨P,Q,np,nq,eq,bld.gate,bld.passage, ?_⟩
    have e : passageJet r (u i) (v i) (d i) (m i) f g l = T' := by
      apply Matrix.ext_of_mulVec_single
      intro j
      ext ⟨b,k⟩
      rw [read, read']
    rw [e]
    exact ink.tender
  obtain ⟨s, hs, fields⟩ := eventually_iff_exists_mem.mp per
  choose! P Q np nq eq na nt tendering using fields
  have ev := eventually_mem_set.mpr hs
  have ft : Fare (waters F) T (duty L (broad F m)) :=
    fare_rate h.mill.right (2*H) (ev.mono nt)
  refine ⟨h.mill, ?_, ft, fare_rate h.mill.right (2*H) (ev.mono na), P, Q,
    load_rate h.mill.one h.mill.right h.mill.left h.mill.left (ev.mono np),
    load_rate h.mill.one h.mill.right h.mill.right h.mill.left (ev.mono nq),
    ev.mono eq⟩
  exact ⟨(Portage.clean r).duo_legal h.twins, rotates ρ, rotates ρ, h.mill.left, h.mill.right,
    ⟨_, ft⟩, D, δ, η, away, (ok.placements x).comp ux, (ok.placements y).comp vy,
    ev.mono tendering⟩

public theorem Piermaster.of_prerequisites : Piermaster where
  ropes := Lift.ropes
  waybill := Lift.waybill

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
