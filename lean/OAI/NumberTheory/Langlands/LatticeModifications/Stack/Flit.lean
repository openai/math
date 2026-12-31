module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Theme.Audience
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Plaque
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fleck
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Banner
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
import OAI.NumberTheory.Langlands.LatticeModifications.Mooring
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Occupancy through fleck movement

Enlarge while retaining admissibility and area control. Then moving
tickets fall under the Collar criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Anchor Filter _root_.Topology Set _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {I : Type} {y : ℕ → S.QuakeShape} {U : UFrame I}
  {r : Station I l y} {k : ℕ} {x : l.RootDay (y k)}

def recut (f : Fleck r.v k) (s : Plaque S) :=
  {f with blot := {f.blot with mask := s}}

def point (r : Station I l y) (A : Badges) (f : Fleck r.v k) :
    Theme (r.poses A) where
  area := r.spot A f
  r q := r.s0.sigma A * f.blot.rent q

/-- The actual tests, with the mask allowed to move year by year. -/
def flit (r : Station I l y) (A : Badges) (f : Fleck r.v k) (q : ℝ)
    (m : I → Plaque S) (g : Gauge U) : Ticket (r.poses A) :=
  fun _ => {a | a.2 ∈ r.spot A (recut f (m a.1)) a.1 (g.w a.1 * q⁻¹)}

namespace Flit

open Topology.Langlands

variable {A : Badges} {f : Fleck r.v k}

private lemma mono {m n : I → Plaque S} {q}
    (h : ∀ᶠ i in U.f, m i ≤ n i) :
    Notebook.Subticket (U := U) (flit r A f q m) (flit r A f q n) := by
  intro g _
  filter_upwards [h] with i hi
  rintro P ⟨⟨hj,z,hz,c,a,ha,e⟩,hp⟩
  exact ⟨⟨hj,z,hz,c,a,hi ha,e⟩,hp⟩

private lemma smaller {a b : Plaque S} (h : (recut f a).FirstLight U x) (le : b ≤ a) :
    (recut f b).FirstLight U x :=
  ⟨h.reads.mono (prod_mono (closure_mono le) (Subset.refl _)), h.near⟩

private lemma bigger [HaveLocale] (h : f.FirstLight U x) (co : IsCO (l.dayK x)) :
    ∃ a, (recut f a).FirstLight U x ∧
      closure (↑f.blot.mask : Set (Offset S.n F)) ⊆ interior (↑a : Set (Offset S.n F)) := by
  let := l.action
  obtain ⟨a,op,sub,ha⟩ := l.geometry_OK.widen_reads co h.reads
  exact ⟨a, ⟨ha,h.near⟩, sub.trans (interior_maximal (Subset.refl _) op)⟩

/-- All ticket offers already live in one bounded quay: we needn't restrict further. -/
theorem moored [HaveLocale]
    (hf : f.FirstLight U x) (co : IsCO (l.dayK x))
    (ord : (y k).Ordinary) (w : S.clock.Native p ((y k).order false) f.blot.w)
    (hj : A.slots = {k})
    {m : I → Plaque S} (hm : Follows U.f f.blot.mask m) {q} (hq : 0 < q)
    (g : Gauge U) :
    ∃ n, ∀ᶠ i in U.f, ∀ P n', ⟨i,P⟩ ∈ flit r A f q m g n' → r.Quay A n i P := by
  obtain ⟨a,h,sub⟩ := bigger hf co
  have le : ∀ᶠ i in U.f, m i ≤ a :=
    (hm.outer _ isOpen_interior sub).mono fun _ hi => hi.trans interior_subset
  obtain ⟨b,pos,wide⟩ := g.thick
  obtain ⟨n,k⟩ := r.quay_spot h w ord (mul_pos pos (inv_pos.mpr hq)) hj
  refine ⟨n, ?_⟩
  filter_upwards [wide, k, mono (n := fun _ => a) (A := A) (f := f) (q := q) le g 0]
    with i hi ok sub P _ hP
  apply ok
  apply r.spot_down _ (recut f a) _ w (mul_le_mul_of_nonneg_right hi (inv_nonneg.mpr hq.le))
  exact sub P hP

private lemma fee_close (q d : ℝ) (δ : ℝ) (pos : 0 < δ) :
    ∃ v ∈ 𝓝 f.blot.area, ∀ a : Plaque S, Anchor.area a ∈ v →
      |(point r A (recut f a)).fee q d - (point r A f).fee q d| < δ := by
  let g (x : ℝ) := q⁻¹ * (r.s0.sigma A *
    (x * (d*q) ^ (S.clock.totalDim+1) / (S.clock.totalDim+1).factorial / f.blot.jac))
  have cg : Continuous g := by unfold g; fun_prop
  refine ⟨_, cg.continuousAt (Metric.ball_mem_nhds _ pos), fun a hx => ?_⟩
  change |q⁻¹ * (∫ t in (0 : ℝ)..d*q, _ * (recut f a).blot.rent t) -
          q⁻¹ * (∫ t in (0 : ℝ)..d*q, _ * f.blot.rent t)| < δ
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    Blot.integral_rent, Blot.integral_rent]
  exact hx

variable [GenericKit.{0}] {E : Type*} {C : E → Ac.{0}}
  [∀ e, Abel (C e)] [∀ e, TauDepth (C e)] [∀ e, Measured (C e)] [∀ e, LengthComplete (C e)]
  {N : Notebook C (r.poses A)} [HaveLocale] {q : ℝ}

theorem occupies {m : I → Plaque S} (hm : Follows U.f f.blot.mask m)
    (hf : f.FirstLight U x) (co : IsCO (l.dayK x)) (hq : 0 < q)
    (prof : ∀ g : Fleck r.v k, g.FirstLight U x → g.blot.w = f.blot.w →
      N.Profile (U := U) ((point r A g).tickets q) ((point r A g).fee q))
    [Nonempty E] {J : N.Pages} (cert : (point r A f).Cert N U q J) :
    N.Occupied (U := U) (flit r A f q m) J ((point r A f).r q) := by
  have : Measure.Regular (Offset.Haar S.n F S.b) :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have c : N.Collar (U := U) ((point r A f).tickets q) (flit r A f q m)
      ((point r A f).fee q) := by
    constructor
    · intro δ hδ
      obtain ⟨_,v,close⟩ := fee_close (A := A) (f := f) q 1 δ hδ
      obtain ⟨a,ha,le,me⟩ := hm.smaller v
      refine ⟨_, _, prof (recut f a) ?_ rfl,
        mono (q := q) (A := A) (f := f) (m := fun _ => a) (n := m) le, ?_⟩
      · exact smaller (f := f) (a := f.blot.mask) (b := a) hf ha
      · linarith [(abs_lt.mp (close a me)).1]

    · intro d δ _ hδ
      obtain ⟨b,hb,e⟩ := bigger hf co
      obtain ⟨_,v,close⟩ := fee_close (A := A) (f := f) q d δ hδ
      obtain ⟨a,ha,le,me,s⟩ := hm.bigger v isOpen_interior e
      have hf' := smaller (b := a) hb (s.trans interior_subset)
      refine ⟨_, _, prof (recut f a) hf' rfl,
        mono (q := q) (A := A) (f := f) (m := fun _ => f.blot.mask) (n := fun _ => a)
          (Eventually.of_forall fun _ => ha),
        mono (q := q) (A := A) (f := f) (m := m) (n := fun _ => a) le, fun _ => monotone_const, ?_⟩
      linarith [(abs_lt.mp (close a me)).2]
  exact c.profile.occupied cert.size
    (c.covers (prof f hf rfl) (cert.covers hq))
    (Theme.deriv_fee (continuous_const.mul f.blot.rent_continuous) hq)

end Flit
end OAI.NumberTheory.Langlands.LatticeModifications.Stack
