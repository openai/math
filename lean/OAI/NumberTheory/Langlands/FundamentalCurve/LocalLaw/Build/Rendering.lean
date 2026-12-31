module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.LabelCuts
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.ChartLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.EdgeOps
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.LocalRMK
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanBasic

/-!
# Representing ordinary and branched scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type}
variable {L : Type} [Lattice L] [Ranked L] [Window L] {o : L}
  {A : Label D I → Clip L} {z : Vec I} {E : Edges D I}

/-- Good label. -/
abbrev Test (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    (z : Vec I) := {p : Label D I // Fits z p}

/-- Window displays all scores. -/
def Displays (o : L) (A : Label D I → Clip L) (z : Vec I) (E : Edges D I) : Prop :=
  ∃ C : Chart o E.mean, ∀ p, Fits z p → Reads C (A p) (value z E p)

/-- Valid edge presentation as regards domain and self edges. -/
structure Credible (z : Vec I) (E : Edges D I) : Prop where
  localOn (i j) (x) : LocalOn (addresses z i j) (E.S i j x)
  self (i) (x) : E.S i i x = ENNReal.ofReal (z i) • lam.restrict (addresses z i i)

theorem Displays.continuous (h : Displays o A z E) (p) (hp : Fits z p) :
    Continuous (value z E p) :=
  let ⟨_,r⟩ := h; (r p hp).continuous

theorem dose_value {a} (ha : 0 ≤ a) (z : Vec I) (E : Edges D I) (p) :
    value z E (dose a p) = a • value z E p := by
  ext x
  simp [value,dose_f ha,integral_const_mul]

theorem value_edge (z : Vec I) (E : Edges D I) {p : Label D I} (d : p.i ≠ p.j) :
    value z E p = E.score p.i p.j p.f := by
  ext; simp [value,spectra,d,Edges.score]

theorem value_self (z : Vec I) (E : Edges D I) {p : Label D I} (d : p.i = p.j) (x) :
    value z E p x = z p.i * ∫ u, p.f u ∂lam := by
  have h : NTest {1}ᶜ p.f := p.test.mono (fun _ k => k d)
  rw [value,spectra,ite_eq_left d,integral_smul_measure,h.toTestOn.restrict,
    ENNReal.toReal_ofReal (z.pos _).le,smul_eq_mul]

private theorem lam_local (a : ℝ) {U : Set D} (h : MeasurableSet U) (s : U ⊆ {1}ᶜ) :
    LocalOn U (ENNReal.ofReal a • lam.restrict U) :=
  ⟨by rw [Measure.smul_apply,Measure.restrict_apply h.compl]; simp,
    fun K k t => by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((locFin_lam.mono s).of_le Measure.restrict_le_self k t)⟩

namespace Credible

theorem zone_local (h : Credible z E) (i j) (x) :
    LocalOn (zone z i j) (spectra z E i j x) := by
  by_cases d : i = j
  · rw [zone,spectra,ite_eq_left d,ite_eq_left d]
    exact lam_local _ (measurableSet_singleton _).compl Subset.rfl
  rw [zone,spectra,ite_eq_right d,ite_eq_right d]
  simpa only [addresses_eq d] using h.localOn i j x

theorem integrable (h : Credible z E) {p} (k : Fits z p) (x) :
    Integrable p.f (spectra z E p.i p.j x) :=
  (h.zone_local ..).loc.integrable { p.test with support := k }

theorem value_eq (h : Credible z E) {p : Label D I}
    (k : tsupport p.f ⊆ addresses z p.i p.j) : value z E p = E.score p.i p.j p.f := by
  by_cases d : p.i = p.j
  · rw [← d] at k
    have v : TestOn _ p.f := { p.test with support := k }
    ext x
    rw [value_self z E d,Edges.score,← d,h.self,integral_smul_measure,v.restrict,
      ENNReal.toReal_ofReal (z.pos _).le,smul_eq_mul]
  exact value_edge z E d

end Credible

section

variable {X : Type} [TopologicalSpace X] {m : Mean X} {C : Chart o m}
  {F G : Clip L} {f g : X → ℝ}

theorem Reads.eq (r : Reads C F f) (s : Reads C G g) (h : Same o F G) :
    f = g :=
  le_antisymm (r.le_of_pre s h.below) (s.le_of_pre r h.symm.below)

theorem Reads.mean (r : Reads C F f) {a} (h : Costs F a) :
    m.expect f = a :=
  sub_right_injective ((r.rank o).symm.trans (h.rank o))

theorem Reads.eq_of_tight (r : Reads C F f) {a} (h : Costs F a) (k : F.TightAt o a) (x) :
    f x = a := by
  by_contra e
  have b := (r.tightAt_iff a).mp k
  have u := C.full (fun y => a - f y) (continuous_const.sub r.continuous)
    (fun y => sub_nonneg.mpr (b y)) ⟨x, sub_pos.mpr ((b x).lt_of_ne e)⟩
  rw [m.expect_sub,m.expect_const,r.mean h,sub_self] at u
  exact lt_irrefl _ u

end

/-- Distinct-address test as label. -/
def onEdge {i j : I} (d : i ≠ j) {f : D → ℝ} (h : NTest (allowed (z i) (z j)) f) :
    Test D z :=
  ⟨⟨i,j,f,h.mono (fun _ _ e => False.elim (d e))⟩, by simpa [Fits,zone,d] using h.support⟩

theorem render (v : Valid o A) (z : Vec I)
    (g : ∀ p, Fits z p → Calibrated o (A p))
    (self : ∀ p : Label D I, p.i = p.j →
      let a := z p.i * ∫ u, p.f u ∂lam
      Costs (A p) a ∧ (A p).TightAt o a) :
    ∃ E, Credible z E ∧ Displays o A z E := by
  classical
  obtain ⟨X,C,s,r⟩ := chart (F := fun p : Test D z => A p)
    (fun p => g _ p.property) (fun _ _ => v.commute _ _)
  have rep (i j : I) (d : i ≠ j) (x : X.space) : ∃ μ, LocalOn (allowed (z i) (z j)) μ ∧
      ∀ f h, s (onEdge d (f := f) h) x = ∫ u, f u ∂μ := by
    apply represent (isOpen_allowed ..)
    · exact fun _ _ => (r _).nonneg x
    intro f h g k
    exact congrFun ((r (onEdge d (h.add k))).eq ((r (onEdge d h)).mul (r (onEdge d k)))
      (v.add _ _ _ _ _ _ _)) x
  choose μ loc read using rep
  let E : Edges D I := ⟨X,fun i j x => if d : i ≠ j then μ i j d x
    else ENNReal.ofReal (z i) • lam.restrict (addresses z i i)⟩
  refine ⟨E,⟨?_, fun _ _ => by simp [E]⟩,C,?_⟩
  · intro i j x
    dsimp only [E]
    by_cases d : i = j
    · subst j
      rw [dite_eq_right (not_not_intro rfl)]
      exact lam_local _ (isOpen_addresses ..).measurableSet (fun _ h => h.2 rfl)
    rw [dite_eq_left d,addresses_eq d]
    exact loc _ _ d x
  intro p h
  have b := r ⟨p,h⟩
  suffices value z E p = s ⟨p,h⟩ by rw [this]; exact b
  ext x
  by_cases d : p.i = p.j
  · rw [value_self z E d]
    exact (b.eq_of_tight (self p d).1 (self p d).2 x).symm
  rw [value_edge z E d,Edges.score]
  dsimp only [E]
  rw [dite_eq_left d]
  exact (read _ _ d x p.f { p.test with support := by simpa [Fits,zone,d] using h }).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
