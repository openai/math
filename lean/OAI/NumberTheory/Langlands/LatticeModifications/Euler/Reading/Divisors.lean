module

public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Nil
public import OAI.NumberTheory.Langlands.AG.StalkFlat
public import OAI.NumberTheory.Langlands.AG.QC.Colimits

import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Projection
import OAI.NumberTheory.Langlands.AG.Generic
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.PushMapAt
import OAI.NumberTheory.Langlands.AG.QC.PushMate
import OAI.NumberTheory.Langlands.AG.MorphismsAtlas
import OAI.NumberTheory.Langlands.AG.QC.DenseTest
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.PushScheme

/-!
# Reading Euler degrees as Chow degrees

A small verification path that Euler degrees compute the *ordinary*
intersection numbers, even proper over arbitrary fields, by checking
the defining rules of cycle-level intersection.
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Euler
open AG Space QC
namespace Reading

variable {k : Type} [Field k] {X : Space k}

/-- Proper integral with specified generic point. -/
structure Whole (x : X.Pt) (d : ℕ) : Prop where
  proper : Proper (toPt X)
  red : Reduced X
  gen (y : X.Pt) : x ≤ y
  dim : iDim x = d

/-- Comparison by rational section of L. -/
abbrev Comparison (x : X.Pt) (L : Line X) :=
  (pull (ofStalk x)).obj L.dual.sheaf ≅ (pull (ofStalk x)).obj (unit X)

/-- Present two fractional ideals in the generic line by
a pair of monomorphisms, isos generically and inducing comparison σ. -/
structure Span {x : X.Pt} {L : Line X} (σ : Comparison x L) where
  H : QC X
  a : H ⟶ unit X
  b : H ⟶ L.dual.sheaf
  ma : Mono a
  mb : Mono b
  ia : IsIso ((pull (ofStalk x)).map a)
  ib : IsIso ((pull (ofStalk x)).map b)
  eq : (pull (ofStalk x)).map b ≫ σ.hom = (pull (ofStalk x)).map a

def read (a : R X) : Cy X →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ fun x => deg _ (bc (redPt x).ι a)

/-- Ambient module cycle evaluation, under support/dimension hypothesis. -/
structure Reads (M : QC X) (d : ℕ) : Prop where
  coeff (x : X.Pt) : if iDim x = d then
      M.stalkLength x ≠ ⊤ ∧ M.cycle d x = M.qLength x
    else M.cycle d x = 0
  agrees {a : R X} (ha : a ∈ I X ^ d) :
    integrate M a = read a (M.cycle d)

/-- Divisor as cycle using a presentation of a rational section. -/
structure Cut {d : ℕ} {x : X.Pt} (_h : Whole x (d+1)) {L : Line X} {σ : Comparison x L}
    (s : Span σ) : Prop where
  a : Reads (cokernel s.a) d
  b : Reads (cokernel s.b) d
  degree {r : R X} (hr : r ∈ I X ^ d) :
    deg X (c L.cls * r) = read r ((cokernel s.a).cycle d - (cokernel s.b).cycle d)

variable (k) in
structure Certificate : Prop where
  finite (X : Space k) : Proper (toPt X) → dim X ≠ ⊤
  stalk {X : Space k} (hp : Proper (toPt X)) (x : X.Pt) :
    IsStalk x (stalkPoint x)
  point {X : Space k} (hp : Proper (toPt X)) (x : X.Pt) (d : ℕ) (hd : iDim x = d) :
    ClosedImm (redPt x).ι ∧
    ∃ y, ptMap (redPt x).ι y = x ∧ Whole y d
  components {X : Space k} {d : ℕ} (h : ProperDim X d) :
    Reads (unit X) d
  sectionExists {X : Space k} {d : ℕ} {x : X.Pt} (h : Whole x d) (L : Line X) :
    Nonempty (Comparison x L)
  span {X : Space k} {d : ℕ} {x : X.Pt} (h : Whole x d) {L : Line X} (σ : Comparison x L) :
    Nonempty (Span σ)
  cut {X : Space k} {d : ℕ} {x : X.Pt} (h : Whole x (d+1))
    {L : Line X} {σ : Comparison x L} (s : Span σ) : Cut h s
  base {X : Space k} {x : X.Pt} (h : Whole x 0) :
    ∃ A : CommAlgCat.{0} k, Nonempty (Spec A ≅ X) ∧ IsField A ∧ Module.Finite k A ∧
      deg X 1 = Module.finrank k A


section
variable (hp : Proper (toPt X))

lemma read_gen (a : R X) (x : X.Pt) :
    read a (Cy.gen x) = deg _ (bc (redPt x).ι a) := by
  rw [read, Cy.gen, Finsupp.linearCombination_single, one_smul]

include hp
private lemma closed_red (x : X.Pt) : ClosedImm (redPt x).ι :=
  have := hp.ftSep
  closedImm_red isClosed_closure

private lemma piece (x : X.Pt) (d : ℕ) (hd : iDim x = d) :
    ∃ y, ptMap (redPt x).ι y = x ∧ Whole y d := by
  obtain ⟨y,hy⟩ : x ∈ Set.range (ptMap (redPt x).ι) :=
    (range_red _).symm.subset (subset_closure rfl)
  have hc := closed_red hp x
  refine ⟨y,hy, hc.finiteMap.proper.comp hp, reduced_red _, fun z => ?_, ?_⟩
  · apply hc.pt.isInducing.specializes_iff.mp
    rw [hy,specializes_iff_mem_closure]
    exact (range_red _).subset ⟨_,rfl⟩
  · rw [← iDim_eq_of_dimCl (dimCl_of_closedEmbedding hc.pt y),hy,hd]

variable [HigherAPI] [ProperAPI] [GLengthExact k]

lemma reads {M : QC X} {d : ℕ} (hm : M.CohOn (dimLE X d)) :
    Reads M d := by
  have := hp.ftSep
  constructor
  · intro x; split
    · exact ⟨hm.length_ne_top ‹_›, hm.cycle_apply ‹_›⟩
    · by_contra h
      exact ‹_ ≠ _› ((hm.cycle_support x).mp (Finsupp.mem_support_iff.mpr h)).2
  intro a ha
  have he := additive hp (dimLE X d) a
  let t := K0.lift (CohOn (dimLE X d)) (fun M => integrate M a)
  have realize {z : Cy X} (hz : z ∈ Cy.graded X d) :
      ∃ v, G.cycle X d v = z ∧ t v = read a z := by
    refine Cy.supported_induction hz ⟨0,by simp⟩ ?_ ?_ ?_
    · rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
      exact ⟨x+y,map_add .., by rw [map_add,hx,hy,map_add]⟩
    · rintro r _ ⟨x,rfl,hx⟩
      exact ⟨r • x,map_smul .., by rw [map_smul,hx,map_smul]⟩
    · intro x (hx : iDim x = d)
      rw [read_gen, deg_closed hp (closed_red hp x)]
      exact ⟨_,G.cycle_point hx,K0.lift_cl he (G.point_cohDim hx.le)⟩
  obtain ⟨v,hv,hv'⟩ := realize (M.cycle_graded d)
  obtain ⟨w,hw⟩ := GLengthExact.cycle_exact X d (G.cl _ M - v)
    (by rw [map_sub,G.cycle_cl hm,hv,sub_self])
  rw [← hv',← K0.lift_cl he hm,← sub_eq_zero,← map_sub,← hw]
  clear hw
  induction w using K0.induction with
  | cl W h =>
    have le := dimLE_mono (X := X) (show (d : ℤ)-1 ≤ d by omega)
    rw [G.incl_cl le h,K0.lift_cl he (h.mono le)]
    exact vanishing hp h ha
  | _ => simp [*]
end

section
variable {x : X.Pt} {d : ℕ}

private lemma finite_unit : (unit X).IsFinite := finite_line (Line.one X)

variable [GLengthExact k] (h : Whole x (d+1))
include h

private lemma smaller {M N : QC X} (f : M ⟶ N)
    (hi : IsIso ((pull (ofStalk x)).map f)) (hn : N.IsFinite) :
    (cokernel f).CohOn (dimLE X d) := by
  have := h.proper.ftSep
  refine ⟨hn.quotient (cokernel.π f), fun y hy => ?_⟩
  have ne : x ≠ y := by
    rintro rfl
    obtain ⟨z,hz⟩ : x ∈ Set.range (ptMap (ofStalk x)) :=
      (range_ptMap_ofStalk _).symm.subset (show x ≤ x from le_rfl)
    let F := pull (ofStalk x)
    have hz' : IsZero (F.obj (cokernel f)) := by
      refine (IsZero.iff_id_eq_zero _).mpr ?_
      rw [← cancel_epi (F.map (cokernel.π f)), Category.comp_id, comp_zero,
          ← cancel_epi (F.map f),← F.map_comp,cokernel.condition,F.map_zero,comp_zero]
    have eq := (IsFinite.zero hz').eq_empty.mpr hz'
    rw [show F = pull _ from rfl,smallSupport_pull] at eq
    exact (Set.ext_iff.mp eq z).mp (by rwa [Set.mem_preimage,hz])
  have ht := GLengthAPI.t0 X
  have lt := iDim_lt (GLengthAPI.dim_finite _) ((h.gen y).lt_of_ne ne)
  rw [h.dim] at lt
  rw [mem_dimLE]
  omega


private lemma cut [HigherAPI] [ProperAPI]
    {L : Line X} {σ : Comparison x L} (s : Span σ) : Cut h s := by
  have := h.proper.ftSep
  have ha := smaller h s.a s.ia finite_unit
  have hb := smaller h s.b s.ib (finite_line _)
  have ra := reads h.proper ha
  have rb := reads h.proper hb
  have := s.ma
  have := s.mb
  have hh := finite_unit.subobject
    (noethCharts_of_finiteType h.proper.finiteType.locallyFiniteType) s.a
  refine ⟨ra, rb, fun {r} hr => ?_⟩
  rw [map_sub, ← ra.agrees hr, ← rb.agrees hr,
    deg, c, sub_mul, one_mul, map_sub,
    ← Line.cls_dual, integrate_e_mul, integrate_iso (tensorLid _),
    integrate_rel h.proper (.cokernel s.a) hh finite_unit ha.finite,
    integrate_rel h.proper (.cokernel s.b) hh (finite_line _) hb.finite]
  abel

end

section
variable {d : ℕ} {x : X.Pt} (h : Whole x d)
include h

private lemma exists_comp (L : Line X) : Nonempty (Comparison x L) := by
  have := h.proper.ftSep
  obtain ⟨f⟩ := Line.Frame.nonempty L.dual ((ofStalk x).app (𝟙 _))
  exact ⟨(specEv (stalk x)).preimageIso f.coeffL.toModuleIso⟩

private lemma span_mono [FTSep X] {M P : QC X} (hm : M.IsBundle)
    (f : M ⟶ P) [IsIso ((pull (ofStalk x)).map f)] : Mono f := by
  constructor
  intro T g g' e
  let F := pull (ofStalk x)
  have eq : F.map g = F.map g' := by
    rw [← cancel_mono (F.map f),← F.map_comp,e,F.map_comp]
  have den : Dense ({x} : Set _) :=
    fun y => specializes_iff_mem_closure.mp (h.gen y)
  refine hom_ext_dense h.red hm (den.mono ?_)
  intro y eqy; change y = x at eqy; subst y
  obtain ⟨z,hz⟩ : x ∈ Set.range (ptMap (ofStalk x)) :=
    (range_ptMap_ofStalk _).symm.subset (show x ≤ x from le_rfl)
  induction z using Pt.inductionField with
  | point K t =>
    rw [ptMap_point] at hz
    exact ⟨_,_,_,hz,fun m => congrArg (fun g : F.obj T ⟶ F.obj M => g.app t m) eq⟩

private lemma span {L : Line X} (σ : Comparison x L) : Nonempty (Span σ) := by
  have := h.proper.ftSep
  let f := ofStalk x
  let F := pull f
  let T := F.obj (unit X)
  let u := pushHomEquiv f (unit X) T (𝟙 _)
  let v := pushHomEquiv f _ T σ.hom
  let ε := pushCounit f T
  have : IsIso ε := isIso_pushCounit ((IsAffine.spec _).affine_to _) _
  have hu : F.map u ≫ ε = 𝟙 _ := pushHomEquiv_counit _
  have hv : F.map v ≫ ε = σ.hom := pushHomEquiv_counit _
  have iu : IsIso (F.map u) := by
    have : IsIso (F.map u ≫ ε) := hu.symm ▸ inferInstanceAs (IsIso (𝟙 T))
    exact IsIso.of_isIso_comp_right _ ε
  have iv : IsIso (F.map v) := by
    have : IsIso (F.map v ≫ ε) := hv.symm ▸ inferInstanceAs (IsIso σ.hom)
    exact IsIso.of_isIso_comp_right _ ε
  have := span_mono h (Line.one X).isLine.isBundle u
  have := span_mono h L.dual.isLine.isBundle v
  have : PreservesFiniteLimits F := (flat_ofStalk x).leftExact
  have sq := (IsPullback.of_hasPullback u v).map F
  refine ⟨⟨_, Limits.pullback.fst u v, Limits.pullback.snd u v, inferInstance,inferInstance,
    sq.isIso_fst_of_isIso, sq.isIso_snd_of_isIso, ?_⟩⟩
  change F.map _ ≫ σ.hom = F.map _
  rw [← hv, ← Category.assoc, ← sq.w, Category.assoc, hu, Category.comp_id]

end
section

variable [GLengthExact k]

private lemma base [HigherAPI] [ProperAPI] {x : X.Pt} (h : Whole x 0) :
    ∃ A : CommAlgCat.{0} k, Nonempty (Spec A ≅ X) ∧ IsField A ∧ Module.Finite k A ∧
      deg X 1 = Module.finrank k A := by
  have := h.proper.ftSep
  have full (y : X.Pt) : y ≤ x := by
    by_contra hn
    exact (iDim_lt (GLengthAPI.dim_finite X) ((h.gen y).lt_of_not_ge hn)).not_ge
      (by rw [h.dim]; simpa using iDim_nonneg y)
  have iso : IsIso (ofResidue x) :=
    (Space.isIso_iff_bijective _).mpr fun _ => ⟨app_injective _, fun y =>
      h.red.residue_lift_of_isMin (fun _ _ => h.gen _) y (fun _ => full _)⟩
  refine ⟨residue x, ⟨asIso (ofResidue x)⟩, Field.toIsField _, ?_⟩
  have aff : Affine (toPt X) := (show IsAffine X from ⟨_, ⟨asIso (ofResidue x)⟩⟩).affine_to _
  let u : pt k (CommAlgCat.of k k) := ()
  have : IsIso (ofPoint u) := inferInstanceAs (IsIso (ptIso k).inv)
  have sq : IsPullback (ofResidue x) (Spec.map (fromBase (residue x))) (toPt X) (ofPoint u) :=
    .of_horiz_isIso ⟨Subsingleton.elim ..⟩
  have := isIso_pushEvMap aff sq
  let e := ((asIso (pushEvMap sq)).app (unit X)).toLinearEquiv
  let g : (unit X).H 0 ≃ₗ[k] residue x :=
    { toEquiv := e.toEquiv
      map_add' := fun _ _ => e.map_add ..
      map_smul' := fun a m =>
        (e.map_smul a m).trans (Algebra.smul_def a (show residue x from e m)).symm }
  have := h.proper.finite_H finite_unit 0
  refine ⟨Module.Finite.equiv g, ?_⟩
  have hc : (unit X).Acyclic :=
    (HigherAPI.acyclic_iff _).mpr (HigherAPI.acyclicOver_affine aff _)
  change integrate (unit X) (Euler.e (Line.one X).cls) = _
  rw [integrate_e, chi_iso (tensorLid _)]
  change ((unit X).chi : ℝ) = _
  rw [hc.chi,Int.cast_natCast,g.finrank_eq]

lemma certificate_mod [HigherAPI] [ProperAPI] : Certificate k where
  finite X hp := have := hp.ftSep; GLengthAPI.dim_finite X
  stalk hp x := have := hp.ftSep; isStalk _
  point hp x d hd := ⟨closed_red hp x, piece hp x d hd⟩
  components h := by
    have := h.proper.ftSep
    exact reads h.proper (finite_unit.cohOn.mono
      ((dim_le_nat (GLengthAPI.dim_finite _) _).mp h.dim_le))
  sectionExists h L := exists_comp h L
  span h := span h
  cut h := cut h
  base h := base h

end
end Reading
end OAI.NumberTheory.Langlands.LatticeModifications.Euler
