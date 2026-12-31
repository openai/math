module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Single
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Bin.Box
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.Projective
import OAI.NumberTheory.Langlands.AG.Fibers
import Mathlib.RingTheory.QuasiFinite.Basic

/-!
# Geometry of monic projections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Function

variable {k : Type} [Field k] {A B : CommAlgCat.{0} k}

lemma isolated_finite {f : A ⟶ B} (h : f.hom.toRingHom.Finite)
    (x : pt k ⟶ Spec B) : IsolatedAt (Spec.map f) x := by
  let := f.hom.toRingHom.toAlgebra
  have : Module.Finite A B := h
  let p := ptSpec B (bpt x)
  let s := primeMap f ⁻¹' {primeMap f p} \ {p}
  have hs : s.Finite := (Algebra.QuasiFinite.finite_comap_preimage_singleton _).sdiff
  have av : p ∉ closure s := by
    rw [← Set.biUnion_of_singleton s, hs.closure_biUnion]
    intro e
    obtain ⟨y, ⟨hy, ne⟩, spec⟩ := Set.mem_iUnion₂.mp e
    apply ne
    apply PrimeSpectrum.ext
    exact Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) _ _
      ((PrimeSpectrum.le_iff_specializes ..).mpr (specializes_iff_mem_closure.mpr spec))
      (congrArg PrimeSpectrum.asIdeal hy)
  refine ⟨_, isClosed_closure.isOpen_compl.preimage (ptSpec _).continuous,
    av, fun y hy e => (ptSpec _).injective ?_⟩
  by_contra ne
  have eq := congrArg (ptSpec _) e
  rw [ptSpec_ptMap, ptSpec_ptMap] at eq
  exact hy (subset_closure (show ptSpec B y ∈ s from ⟨eq, ne⟩))

namespace Bin

variable {p q : Polynomial A}

abbrev π (p : Polynomial A) := Spec.map (into p)

lemma finiteMap (mon : p.Monic) : FiniteMap (π p) :=
  (finiteMap_spec _).mpr (finite mon)

lemma isolated (mon : p.Monic) (x) : IsolatedAt (π p) x :=
  isolated_finite (finite mon) _

lemma qp [AmpleAPI] [QP (Spec A)] (mon : p.Monic) : QP (Spec (box p)) :=
  QuasiProjMap.qp
    ((finiteMap mon).projMap.quasiProjMap.comp (g := toPt _) QP.quasiProjMap)

lemma bflat [AmpleAPI] [QP (Spec A)]
    [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] [Kit k]
    (mon : p.Monic) : BFlat (π p) 0 := by
  rw [QPFlatAPI.flat]
  exact ⟨qp mon, .of_onCharts (.of_spec (flat mon)),
    ((integralMap_spec _).mpr (finite mon).to_isIntegral).fibersPureDim⟩

abbrev incl (h : q ∣ p) := Spec.map (trim h)

lemma incl_closed (h : q ∣ p) : ClosedImm (incl h) :=
  (closedImm_spec _).mpr (trim_surj _)

lemma incl_π (h : q ∣ p) : incl h ≫ π p = π q := by
  rw [incl, π, ← Spec.map_comp, into_trim]

lemma mem_trim (h : q ∣ p) (x : (Spec (box q)).Pt) :
    form p q ∈ (ptSpec _ (ptMap (incl h) x)).asIdeal := by
  rw [incl, ptSpec_ptMap]
  change (trim h).hom _ ∈ (ptSpec _ x).asIdeal
  rw [trim_form, form_self]
  exact Ideal.zero_mem _

lemma incl_lift (h : q ∣ p) {x : box p ⟶ baseAlg k} (van : x.hom (form p q) = 0) :
    ∃ y, here y ≫ incl h = here x ∧ y.hom (seed q) = x.hom (seed p) := by
  obtain ⟨y, e⟩ := trim_lift h x van
  refine ⟨y, by rw [← e]; rfl, ?_⟩
  rw [← e, ← trim_seed h]
  rfl

lemma trim_open (h : q ∣ p) {g : Polynomial A} (eq : q * g = p) :
    ∃ j, IsPullback j (𝟙 _) (incl h) (Spec.map (toAway (form p g))) := by
  let a := toAway (form p g)
  have van : a.hom (form p q) = 0 := by
    have unit : IsUnit (a.hom (form p g)) := isUnit_toAway _
    apply unit.mul_left_inj.mp
    rw [zero_mul, ← map_mul, ← map_mul, eq, form_self, map_zero]
  obtain ⟨f, hf⟩ := trim_lift h a van
  have := (incl_closed h).mono
  have e : Spec.map f ≫ incl h = Spec.map a := by rw [← hf]; rfl
  refine ⟨Spec.map f, .mk' (e.trans (Category.id_comp _).symm)
    (fun _ _ _ _ w => (cancel_mono _).mp w)
    (fun _ _ b w => ⟨b, ?_, Category.comp_id _⟩)⟩
  rw [← cancel_mono (incl h), Category.assoc, e, w]

end Bin
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
