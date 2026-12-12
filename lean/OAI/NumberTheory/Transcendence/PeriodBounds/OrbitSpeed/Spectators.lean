module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MovingFrames
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MatrixInsertion
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DensityUniqueness
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CompositionBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.VaryingFrames
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ScaledPrimitives
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.SpectatorCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CayleyMonodromy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.FieldMonodromy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BondDomination
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.FlatFields

/-!
# Spectators

Even without choosing coherent primitives under insertion of constants,
we can read the local coefficient (on Maxwell pairs) unchanged after
adjoining spectators. Key observation: pullback of an appraisal under
adjoining spectators still satisfies all the axioms demanded of appraisals.

Adapted from StateSpace.Beta.Ticketing (IsTariff.pull), here for appraisals
and not just reindexing; credit there, also Balance (Regular.same).
Use ArchLimitData + bill_post as there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open SurfaceEnergy Filter SurfaceMetric MeshCosts MeasureTheory OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology Matrix.Norms.Frobenius ComplexConjugate Cabin

variable [Digit] {A : Arena} {t : Therm}
variable {ι κ : Type} [fi : Fintype ι] [Fintype κ]

lemma OrbitDensityFormula.pin_gl [DecidableEq ι] {x : ComplexState A t ι} {B D}
    (h : OrbitDensityFormula general glCoord x B D) (a b) :
    Tendsto (B.cost (fun z => x.wire (1 + plane a b z))) Vec.pin (𝓝 (D.bill a b)) := by
  have lim := h.pin (Dot.gl (plane a b))
  erw [plane_one a b,plane_I a b] at lim
  exact lim

/-- Isometry with pullback of appraisals. -/
structure Panel (j : StateSpace A t ι → StateSpace A t κ) : Prop where
  iso : Isometry j
  pull {B} (hB : Appraisal B) : ∃ D, Appraisal D ∧ D.MapsTo B j

namespace Panel

lemma comp {j : StateSpace A t ι → StateSpace A t κ} {υ : Type} [Fintype υ]
    {k : StateSpace A t κ → StateSpace A t υ} (b : Panel k) (a : Panel j) :
    Panel (k ∘ j) where
  iso := b.iso.comp a.iso
  pull h := by
    obtain ⟨_,d,f⟩ := b.pull h
    obtain ⟨_,e,g⟩ := a.pull d
    exact ⟨_,e,MeshCosts.compose a.iso.lipschitzWith g f⟩

end Panel

variable [Cabin] [A.FlagInterpolation] [A.Fold] [A.Spry]

section
variable {k : Kind} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {p : k.Plane → S} {g : ConformalMetric S}
    {ρ : deck p → Matrix ι ι ℤ} {f : k.Plane → StateSpace A t ι}

lemma add_spectator [DecidableEq κ] (hc : Coast g p) (hf : StateSpace.House g ρ f) (x : StateSpace A t κ) :
    StateSpace.House g (fun γ => Matrix.fromBlocks (ρ γ) 0 0 1) (fun z => (f z).tensor x) ∧
      StateSpace.price p (fun z => (f z).tensor x) = StateSpace.price p f := by
  have hh : StateSpace.House g (p := p) (fun _ => 1) (fun _ => x) :=
    StateSpace.hosts_const (.shore _ hc) x
  simpa [StateSpace.House.const hc] using hf.tensor hc hh

end

variable [DilationBounds.{1,1}] [Scale.{1,1}]

namespace Panel

lemma make [di : DecidableEq ι] [DecidableEq κ] {j : StateSpace A t ι → StateSpace A t κ}
    (a : Isometry j) (w : WMap j)
    (lift : ∀ g : Matrix ι ι ℝ, g.det ≠ 0 → ∃ h : Matrix κ κ ℝ,
       h.det ≠ 0 ∧ ∀ x, j (StateSpace.act g x) = StateSpace.act h (j x))
    (pres : ∀ {k : Kind} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {p : k.Plane → S} {g : ConformalMetric S}
      {ρ : deck p → Matrix ι ι ℤ} {f : k.Plane → StateSpace A t ι},
      Coast g p → StateSpace.House g ρ f →
        ∃ τ, StateSpace.House g (p := p) τ (j ∘ f) ∧ StateSpace.price p (j ∘ f) = StateSpace.price p f) :
    Panel j := by
  refine ⟨a, ?_⟩
  intro B hB
  have m := DilationBounds.melt w one_pos (fun _ _ => by rw [one_mul, a.dist_eq]) hB.valid
  have r : (drawn B j 1).MapsTo B j := by
    intro _ _ _ _
    simp [drawn]
  refine ⟨_, ⟨m.valid,?_,?_⟩, r⟩
  · intro f d
    obtain rfl := Subsingleton.elim fi f
    obtain rfl := Subsingleton.elim di d
    intro g hg
    obtain ⟨_,hh,e⟩ := lift g hg
    exact m.keeps (StateSpace.isometry_act hg) (hB.symmetry _ hh) e
  · intro k S _ _ _ _ _ p g hp hg ρ f hf
    have hc := Heat.Harbor.coast hp hg
    obtain ⟨_,h,e⟩ := pres hc hf
    have q : B.J p (j ∘ f) = (drawn B j 1).J p f := by
      unfold Form.J
      rw [MeshCosts.bill_post a r p (hf.admissible.lip hc)]
    rw [← q, hB.price hp hg h, e]
    exact tariff.limit hp hg hf

lemma index (e : ι ≃ κ) : Panel (StateSpace.reindex (A := A) (t := t) e) := by
  classical
  refine make (StateSpace.isometry_reindex _) (StateSpace.wMap_reindex _)
    (fun g hg => ⟨Matrix.reindex e e g, by simpa using hg, fun x => (StateSpace.act_reindex hg e x).symm⟩)
    (fun hc hf => ⟨_,hf.reindex hc e⟩)

lemma tensor (y : StateSpace A t κ) : Panel (fun x : StateSpace A t ι => x.tensor y) := by
  classical
  have a : Isometry (fun x : StateSpace A t ι => x.tensor y) := by
    refine Isometry.of_dist_eq fun x z => ?_
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, StateSpace.sq_tensor]; simp
  refine make a ⟨a.continuous, fun u v h => ?_⟩ (fun g hg => ?_)
    (fun hc hf => ⟨_, add_spectator hc hf y⟩)
  · simpa using StateSpace.wMap_tensor.map u (.const _ y) v h
  · exact ⟨Matrix.fromBlocks g 0 0 1, by simp [hg],
      fun x => by rw [StateSpace.act_tensor hg (by simp), StateSpace.act_one]⟩

end Panel

namespace Slot
variable {x : ComplexState A t ι} {y : ComplexState A t κ}
variable (r : Slot x y)

lemma panel : Panel r.enter :=
  (Panel.index (r.e.prodCongr (Equiv.refl Bool))).comp
    ((Panel.index (Equiv.sumProdDistrib ι r.rest Bool).symm).comp (Panel.tensor _))

variable [DecidableEq ι] [DecidableEq κ] [MeshCosts.CuspComparison.{1}]

/-- Read a block of the bill in the smaller frame, via the corresponding appraisal.

Same pin technique as Reel's bill_reel; there an endomorphism,
here a map between different targets.
-/
lemma bill_block (ho : OrbitLip y) {B} (hB : Appraisal B)
    {D} (M : OrbitDensityFormula general glCoord y B D) :
    ∃ C E, OrbitLip x ∧ Appraisal C ∧ OrbitDensityFormula general glCoord x C E ∧
      ∀ a b, D.bill (r.lin a) (r.lin b) = E.bill a b := by
  have hx : OrbitLip x := ho.imp fun _ => r.orbit
  obtain ⟨C,hC,e⟩ := r.panel.pull hB
  obtain ⟨E,f⟩ := formulas.gl hx hC
  refine ⟨C,E,hx,hC,f.bill,fun a b => ?_⟩
  let L := plane a b
  let g := fun z => 1 + L z
  let T := plane (r.lin a) (r.lin b)
  let k := fun z => 1 + T z
  obtain ⟨s,i,o,z⟩ := mem_nhds_iff.mp (Dot.gl L).ok
  have m : MeshCosts.Match C B (fun w => x.wire (g w)) (fun w => y.wire (k w)) s := by
    intro u hu
    refine ⟨_, r.isometry, e, ?_⟩
    filter_upwards [o.eventually_mem hu] with w hw
    rw [Function.comp_apply, ← r.lift_wire (a := g w) (i hw)]
    change _ = StateSpace.wire (r.lift (1 + L w)) y
    rw [r.affine,r.lift_one]
    have e : T w = r.lin (L w) := by simp [L,T,plane_apply]
    rw [← e]
  have lip := (f.density o g (contDiff_const.add L.contDiff).contDiffOn
    (fun _ h => i h)).1
  have lim := (M.pin_gl (r.lin a) (r.lin b)).congr'
    ((m.cost hB.valid.toLocal o lip).filter_mono (pin_le_ae o z))
  exact tendsto_nhds_unique lim (OrbitDensityFormula.pin_gl f.bill a b)

end Slot

section

omit [Digit] [Cabin] [DilationBounds] [Scale]

lemma spark_pair (a : ℂ) : l 1 1 a = spark false true a := by
  ext (_|_) (_|_) : 2 <;> simp [l,spark]

lemma l_single (a : ℂ) : l 1 0 a = Matrix.single false true a := by
  ext (_|_) (_|_) : 2 <;> simp [l]

lemma Dial.amount (D : Dial Two) (α γ : ℝ) (a : ℂ) :
    D.bill (l α γ a) (l α γ (a * Complex.I)) = ‖a‖^2 * probe D α γ := by
  rw [mul_comm]
  exact D.bill_complex (lMap α γ) a

end

variable [DecidableEq ι] [MeshCosts.CuspComparison.{1}]

lemma OrbitDensityFormula.single
    {P : PairGauge} (hP : Matches P) {f : ι → ComplexState A t Unit}
    (hf : ∀ i, (f i).Maxwell) (ho : OrbitLip (StateSpace.cfamily f))
    {B} (hB : Appraisal B) {D} (M : OrbitDensityFormula general glCoord (StateSpace.cfamily f) B D)
    {i j} (hne : i ≠ j) (a : ℂ) :
    D.bill (spark i j a) (spark i j (a * Complex.I)) = ‖a‖^2 * P.H (f i) (f j) ∧
      D.bill (Matrix.single i j a) (Matrix.single i j (a * Complex.I))
        = ‖a‖^2 * P.X (f i) (f j) := by
  obtain ⟨r,hi,hj⟩ := two_slot f hne
  obtain ⟨C,E,hx,hC,b,e⟩ := r.bill_block ho hB M
  rw [PairGauge.H,PairGauge.X,match_M hP ⟨hf i,hf j,hx⟩ hC b,
    ← E.amount, ← E.amount, ← e, ← e]
  simp [spark_pair,l_single,spark,Slot.lin_single,hi,hj]

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec

/-! ## Fixed-quotient receipts -/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open SurfaceEnergy Filter SurfaceMetric MeshCosts MeasureTheory
open scoped Topology UpperHalfPlane Cabin

variable [Cabin] [Scale.{1,1}] [DilationBounds.{1,1}]

lemma Receipt.tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {s : LevelFourModel} {g} (hg : Fits .hyp s.p g)
    {f : ℍ → StateSpace A t ι} {ρ k} (h : Receipt s g ρ f k) (y : StateSpace A t κ) :
    Receipt s g (fun γ => Matrix.fromBlocks (ρ γ) 0 0 1) (fun z => (f z).tensor y) k := by
  have hc := Heat.Harbor.coast s.fleet hg
  obtain ⟨hh,e⟩ := add_spectator (k := .hyp) hc h.house y
  refine ⟨hh,fun B hB => ?_⟩
  have p := Panel.tensor (ι := ι) y
  obtain ⟨C,hC,r⟩ := p.pull hB
  erw [hB.price s.fleet hg hh, e, ← hC.price s.fleet hg h.house]
  obtain ⟨a,b⟩ := h.read _ hC
  refine ⟨a, fun c => ?_⟩
  have lip := Admissible.lip (T := Kind.hyp.Plane) h.house.admissible hc
  exact (MeshCosts.cost_post p.iso r c.open_source (lip c)).trans (b c)

theorem SpectatorFieldCosts.of_prerequisites [Keel] (q : Helm.Four) : SpectatorFieldCosts where
  both s := by
    -- Choice and integral monodromy as in SurfaceMetric.TillerStep's launch.
    obtain ⟨g,hg⟩ := Keel.gown s.fleet.toModel
    obtain ⟨L,hL⟩ := q.labels
    have hm := IsIntegralRep.of_hom (L.comp s.d.toMonoidHom)
    refine ⟨g,_,hg,water s.fleet hg,hm,fun γ => hL _,?_⟩
    intro _ A _ _ _ t P hP a b h
    suffices r : Receipt s g (fun γ => L (s.d γ)) (pairDisk a b) (P.H a b / 4) from
      ⟨r, fun _ _ _ => r.tensor hg⟩
    refine ⟨q.toRotation.house_pair s.fleet hg h hm
      (fun γ => ⟨↑(s.d γ).val, s.action γ, hL _⟩), fun B hB => ?_⟩
    obtain ⟨D,M⟩ := tuneSU hB h.2.2
    rw [match_H hP h hB (M.asFormula hB).bill]
    have v := q.toRotation.even_pair h hB M
    refine ⟨(v.fee s.fleet.toModel hg).trans (mul_comm _ _), fun c => ?_⟩
    filter_upwards [v.density c] with z hz
    rw [div_eq_inv_mul ‖_‖]
    exact hz

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
