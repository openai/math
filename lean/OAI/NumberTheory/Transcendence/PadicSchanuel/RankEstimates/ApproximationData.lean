module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs.ControlledArcs
public import OAI.RingTheory.TruncatedJetNorm
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ContactJetData
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.SubpowerUnits

/-!
# Archimedean approximation for polynomial contact

Uniform bounds on the approximate polynomial arc ensure that it induces exact
contact jets after reduction. In the common specialization the coordinate and
parameter values are units, while in the arc specialization the polynomial
identities hold exactly.
-/

@[expose] public noncomputable section
open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open Filter LocalJets OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Calibration MvPolynomial
open scoped OAI.RingTheory.JetNorm

variable {I : Type}

structure DiagramScale (r : FilteredTestSystem) (c : GrowthScale I) where
  page : I → InterpolationInput r
  torusCenters : I → TorusCenters r.n
  economy : ∃ D, InterpolationInput.ScoreSystem c D page
  x (j) : SubpowerUnit c (fun i => (torusCenters i).x false j)
  t : SubpowerUnit c (fun i => (torusCenters i).t false)
  t_rate (arc : Bool) : c.ExpRate (fun i => (torusCenters i).t arc) 0
  ℓ_rate (arc : Bool) (k) : c.ExpRate (fun i => (torusCenters i).ℓ arc true arc k) 0
  root (i) : aeval (fun _ => (torusCenters i).t false) (page i).g = 0
  near : ∀ᶠ i in c.U, ∃ b : ArcJet r ℂ,
    ArithmeticArcs.Near (Real.exp (c.k i)) (Real.exp (-(c.k i ^ (1 + c.a / 10)))) r.R
      (page i).f (page i).g (page i).path (page i).divide
      ((torusCenters i).x true) (centeredParameterJet r ((torusCenters i).t true)) b.W

variable {c : GrowthScale I} {s : ℝ} {ρ : LogScale c.U}

namespace ResidueScale

variable (hr : ResidueScale c s ρ) {d : ℝ}
include hr

lemma scalar (hd : d < s) {z : I → ℂ} (hz : c.ExpRate z d) :
    ∃ a, MapsSeq (moderatePlace ρ) z a :=
  MapsSeq.of_mem (hr.dom_rate hd hz)

variable {σ : Type*} [Finite σ] {m : ℕ} {x : I → Jet σ m ℂ}

lemma jet (hd : d < s) (hx : c.ExpRate x d) : ∃ a, MapsJetSeq (moderatePlace ρ) x a :=
  MapsJetSeq.of_mem fun d =>
    hr.dom_rate hd (hx.of_norm_le (.of_forall fun i => Jet.norm_coeff_le d (x i)))

lemma negligible {a : Jet σ m (ModerateResidueField ρ)}
    (hx : MapsJetSeq (moderatePlace ρ) x a) (hd : 1 < d)
    (ht : ∀ᶠ i in c.U, ‖x i‖ ≤ Real.exp (-(c.k i ^ d))) : a = 0 := by
  apply hx.unique
  intro j
  rw [map_zero]
  exact hr.maps_zero hd (ht.mono fun i hi => (Jet.norm_coeff_le j (x i)).trans hi)

end ResidueScale

namespace DiagramScale

variable {r : FilteredTestSystem} (v : DiagramScale r c)

def contactJetData (arc : Bool) (i : I) : ContactJetData r ℂ := (v.page i).contactJetData (v.torusCenters i) arc

lemma x_rate (arc : Bool) (j) : c.ExpRate (fun i => (v.torusCenters i).x arc j) 0 := by
  cases arc
  · exact (v.x j).rate
  · refine (c.expRate_const 2 le_rfl).of_bound ?_
    filter_upwards [v.near] with i hi
    obtain ⟨_, h⟩ := hi
    exact h.point j

lemma swellX_rate (arc : Bool) (j) : c.ExpRate (fun i => centeredCoordinateJet r ((v.torusCenters i).x arc) j) 0 :=
  ((v.x_rate arc j).norm.mul (c.expRate_const _ le_rfl)).of_bound
    (.of_forall fun _ => Jet.norm_expCoordinate_le ..)

-- Extra Unit index to pass directly as a variables bound.
lemma swellT_rate (arc : Bool) (j : Unit) :
    c.ExpRate (fun i => centeredParameterJet r ((v.torusCenters i).t arc)) 0 :=
  ((v.t_rate arc).norm.mul (c.expRate_const _ le_rfl)).of_bound
    (.of_forall fun i => Jet.norm_expCoordinate_le _ tatePeriod (fun _ => (v.torusCenters i).t arc) j)

private lemma jet_int {σ : Type*} [Finite σ] {m : ℕ} (z : ℤ) :
    ‖algebraMap ℤ (Jet σ m ℂ) z‖ ≤ ‖z‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ ℂ _, Jet.norm_algebraMap, eq_intCast, Complex.norm_intCast]
  exact le_rfl

lemma G_rate (arc : Bool) (j) : c.ExpRate (fun i => (v.contactJetData arc i).G j) 0 := by
  obtain ⟨D, h⟩ := v.economy
  unfold contactJetData InterpolationInput.contactJetData
  simpa only [zero_add] using (h.f j).aeval jet_int (v.swellX_rate arc) le_rfl (by simp)

lemma m_rate (arc : Bool) : c.ExpRate (fun i => (v.contactJetData arc i).m) 0 := by
  obtain ⟨D, h⟩ := v.economy
  unfold contactJetData InterpolationInput.contactJetData
  apply GrowthScale.ExpRate.pow _ le_rfl
  simpa only [zero_add] using h.g.aeval jet_int (v.swellT_rate arc) le_rfl (by simp)

lemma path_rate (arc : Bool) (j) :
    c.ExpRate (fun i => (v.contactJetData arc i).path j) (1 - c.a / 2) := by
  obtain ⟨D, h⟩ := v.economy
  unfold contactJetData InterpolationInput.contactJetData
  simpa only [add_zero] using (h.path j).plot.aeval
    (fun a => (norm_algebraMap' _ a).le) (v.swellT_rate arc) le_rfl
    (by linarith only [c.a_lt])

lemma divide_rate (arc : Bool) (j) :
    c.ExpRate (fun i => (v.contactJetData arc i).divide j) (1 - c.a / 2) := by
  obtain ⟨D, h⟩ := v.economy
  unfold contactJetData InterpolationInput.contactJetData
  simpa only [add_zero] using (h.divide j).plot.aeval
    (fun a => (norm_algebraMap' _ a).le) (v.swellT_rate arc) le_rfl
    (by linarith only [c.a_lt])

lemma reduce (hr : ResidueScale c s ρ) (arc : Bool) :
    ∃ a, ContactJetData.Maps (moderatePlace ρ) (v.contactJetData arc) a := by
  choose x hx using fun j => hr.scalar hr.pos (v.x_rate arc j)
  obtain ⟨t, ht⟩ := hr.scalar hr.pos (v.t_rate arc)
  choose ℓ hℓ using fun k => hr.scalar hr.pos (v.ℓ_rate arc k)
  obtain ⟨τ, hτ⟩ := hr.scalar hr.pos (c.expRate_const tatePeriod le_rfl)
  choose G hG using fun j => hr.jet hr.pos (v.G_rate arc j)
  obtain ⟨m, hm⟩ := hr.jet hr.pos (v.m_rate arc)
  choose path hp using fun j => hr.jet hr.margin (v.path_rate arc j)
  choose div hd using fun j => hr.jet hr.margin (v.divide_rate arc j)
  exact ⟨⟨x, t, ℓ, τ, G, m, path, div⟩, hx, ht, hℓ, hτ, hG, hm, hp, hd⟩

variable {a : ContactJetData r (ModerateResidueField ρ)}

lemma τ_ne {arc : Bool} (ha : ContactJetData.Maps (moderatePlace ρ) (v.contactJetData arc) a) : a.τ ≠ 0 := by
  rw [ha.τ.unique (maps_moderateConstant ρ tatePeriod)]
  exact (map_ne_zero _).mpr tatePeriod_ne_zero

lemma x_ne (hr : ResidueScale c s ρ) (ha : ContactJetData.Maps (moderatePlace ρ) (v.contactJetData false) a) (j) : a.x j ≠ 0 :=
  (v.x j).nonzero hr (ha.x j)

lemma t_ne (hr : ResidueScale c s ρ) (ha : ContactJetData.Maps (moderatePlace ρ) (v.contactJetData false) a) : a.t ≠ 0 :=
  v.t.nonzero hr ha.t

lemma m_eq (ha : ContactJetData.Maps (moderatePlace ρ) (v.contactJetData false) a) : a.m = 0 :=
  ha.m.unique (MapsJetSeq.zero.congr (.of_forall fun i =>
    ((v.page i).vanishing (v.torusCenters i) (v.root i)).symm))

private lemma along_X_moved (i : I) (b : ArcJet r ℂ) (j) :
    b.along (((v.page i).contactJetData (v.torusCenters i) true).X j) = ArithmeticArcs.moved ((v.torusCenters i).x true) b.W j := by
  rw [InterpolationInput.along_X, ArithmeticArcs.moved, ArithmeticArcs.exp_of_nil]
  exact Jet.isNilpotent (by simp [b.no_constant])

lemma matching (hr : ResidueScale c s ρ) (ha : ContactJetData.Maps (moderatePlace ρ) (v.contactJetData true) a) :
    ∃ w, a.Match w := by
  obtain ⟨b, hb⟩ := v.near.choice
  have hW (j) : c.ExpRate (fun i => (b i).W j) 0 :=
    (c.expRate_const _ le_rfl).of_bound (hb.mono fun _ hi => hi.increment j)
  choose W hw using fun j => hr.jet hr.pos (hW j)
  have hc (j) : Jet.constant (W j) = 0 := by
    apply (hw j).constant.unique
    simp only [ArcJet.no_constant]
    exact MapsSeq.zero _
  let w : ArcJet r (ModerateResidueField ρ) := ⟨W, hc⟩
  have hm : ArcJet.Maps (moderatePlace ρ) b w := hw
  have hd : 1 < 1 + c.a / 10 := by linarith only [c.a_pos]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro j
    apply hr.negligible (ha.graph hm j) hd
    filter_upwards [hb] with i hi
    rw [contactJetData, InterpolationInput.graph_eq, along_X_moved]
    exact hi.graph j
  · intro j
    apply hr.negligible (ha.marked hm j) hd
    filter_upwards [hb] with i hi
    rw [contactJetData, ContactJetData.marked, along_X_moved]
    exact hi.marked j
  · intro j
    apply hr.negligible (ha.charge hm j) hd
    filter_upwards [hb] with i hi
    simp only [contactJetData, ContactJetData.charge, InterpolationInput.along_G, along_X_moved]
    exact hi.charge j

end DiagramScale
end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
