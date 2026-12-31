module

public import OAI.NumberTheory.Langlands.Reel.Develop
public import OAI.NumberTheory.Langlands.GField.Qi
import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Supplies for the tint construction
-/

@[expose] public noncomputable section

open Set Filter

namespace OAI.NumberTheory.Langlands.Reel

open RepresentationTheory.Langlands

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}

abbrev Site (ι : QpBar ℓ ≃+* ℂ) := Σ D, Port D ι

/-- A cofiltered supply of hubs. -/
structure Water (ι : QpBar ℓ ≃+* ℂ) where
  flow : Filter (Site ι)
  [nb : flow.NeBot]
  loc (x) : ∀ᶠ u in flow, x ∈ range u.2.loc
  num {x} : IsAlgebraic ℚ x → ∀ᶠ u in flow, x ∈ range u.2.num

attribute [instance] Water.nb

variable {S : OpenSubgroup (AbsGal ℚ)}


set_option backward.isDefEq.respectTransparency false in
open IntermediateField in
lemma Water.field (h : Water ι) (E : IntermediateField ℚ (QpBar ℓ)) [FiniteDimensional ℚ E] :
    ∀ᶠ u in h.flow, (E : Set _) ⊆ range u.2.num := by
  obtain ⟨a,r⟩ := Field.exists_primitive_element ℚ E
  filter_upwards [h.num ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom E.val)]
    with u m x hx
  have lt : ℚ⟮a⟯ ≤ (u.2.num.toRatAlgHom.fieldRange.comap E.val) :=
    adjoin_simple_le_iff.mpr m
  rw [r] at lt
  exact @lt ⟨x,hx⟩ mem_top

open _root_.NumberField InfinitePlace in
lemma hue_qi : ImagQuad GField.qi := by
  refine ⟨GField.d_qi, (isTotallyComplex_iff _).mpr fun v =>
    not_isReal_iff_isComplex.mp (fun hv => ?_)⟩
  obtain ⟨x,e⟩ := GField.exists_i
  have t := congrArg (embedding_of_isReal hv) e
  rw [map_pow,map_neg,map_one] at t
  linarith [sq_nonneg (embedding_of_isReal hv x)]


lemma descend_lc {Y : Type*} {f : S → Y} (h : IsLocallyConstant f) :
    ∃ F : GField, ∀ F' : GField, F ≤ F' → ∀ g g' : S,
      F'.proj g = F'.proj g' → f g = f g' := by
  let B := {z : S × S | f z.1 ≠ f z.2}
  have bc : IsClosed B :=
    (((h.comp_continuous continuous_fst).prodMk
      (h.comp_continuous continuous_snd)) (diagonal Y)).isClosed_compl
  let d (z : S × S) : AbsGal ℚ := (z.1 : AbsGal ℚ) / z.2
  have o := (bc.isCompact.image (show Continuous d by unfold d; fun_prop)).isClosed.isOpen_compl
  have n : 1 ∉ d '' B := by
    rintro ⟨⟨g,g'⟩,b,e⟩
    exact b (congrArg _ (Subtype.ext (div_eq_one.mp e)))
  obtain ⟨N,s⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o n
  let F := GField.fixed N.toOpenSubgroup inferInstance
  refine ⟨F,fun E le g g' e => ?_⟩
  have hn := LField.U_le.mpr le (E.proj_eq_one.mp
    (show E.proj (d (g,g')) = 1 by simp [d,e]))
  simp only [F,GField.U_fixed] at hn
  exact not_ne_iff.mp fun h => s hn ⟨(g,g'),h,rfl⟩


lemma descend_matrix {G I R R' : Type} [Group G] [TopologicalSpace G]
    [Fintype I] [DecidableEq I]
    [CommRing R] [TopologicalSpace R] [CommRing R'] [TopologicalSpace R']
    (σ : R →+* R') (e : Topology.IsEmbedding σ)
    (M : MatRep R' G I) (c : Continuous M) (h : ∀ g i j, M g i j ∈ range σ) :
    ∃ N : MatRep R G I, Continuous N ∧ ∀ g, M g = (N g).map σ := by
  choose f eq using h
  let n (g) := Matrix.of (f g)
  have en g : σ.mapMatrix (n g) = M g := Matrix.ext (eq g)
  have inj : Function.Injective (σ.mapMatrix (m := I)) :=
    Matrix.map_injective e.injective
  refine ⟨⟨⟨n, inj (by rw [en,map_one,map_one])⟩,
    fun x y => inj (by change σ.mapMatrix (n _) = σ.mapMatrix (n x * n y); rw [map_mul,en,en,en,map_mul])⟩,
    continuous_matrix fun i j => ?_,fun g => (en g).symm⟩
  apply e.isInducing.continuous_iff.mpr
  exact (c.matrix_elem i j).congr fun g => (eq g i j).symm

end OAI.NumberTheory.Langlands.Reel
