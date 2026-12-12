module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.UniqueAlgebra
import OAI.NumberTheory.Transcendence.MumfordTate.J.Common
import Mathlib.Topology.Algebra.MvPolynomial
import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageGerm

/-! # Adelic matching

Use commensurability as equality of germs at the identity
(`Image.Germ`). We also give the deduction of the intrinsic
characterization from a key uniqueness lemma plus matching
of the maximal cover.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Function

variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Subgroup (GL n ℂ)}
    {n' : Type} [DecidableEq n'] [Fintype n']
    {G' : Subgroup (GL n' ℂ)}
    {m : Type} [DecidableEq m] [Fintype m]
    {H : Subgroup (GL m ℂ)}
    {m' : Type} [DecidableEq m'] [Fintype m']
    {H' : Subgroup (GL m' ℂ)}

open Filter Topology
open scoped Adeles

namespace QSurjection

variable {p : H →* G} (h : QSurjection p)
variable {R : Type} [CommRing R] [Algebra ℚ R]

def push (h : QSurjection p) (R : Type) [CommRing R] [Algebra ℚ R] :
    h.source.defined.modelSubgroup R →* h.target.defined.modelSubgroup R :=
  (show Regular (G.subtype.comp p) from h.regular.subtype_val).mapModelSubgroup
    h.rational _ _ (fun x => (p x).prop) R

lemma push_factor {L : H' →* H} {q : H' →* G} (hL : QSurjection L)
    (hq : QSurjection q) (e : ∀ y, p (L y) = q y) (x) :
    h.push R (hL.push R x) = hq.push R x :=
  Subtype.ext (hL.regular.subtype_val.evalModel_comp hL.rational _ (fun y => (L y).prop) _
    h.regular.subtype_val h.rational hq.regular.subtype_val hq.rational
    (fun y => congrArg Subtype.val (e y)) x)

lemma push_identity (hc : QConnected G) (x) :
    (identity hc).push R x = x :=
  Subtype.ext (regular_subtype_val.evalModel_val rationalOn_val _ x)

lemma map_push (φ : R →ₐ[ℚ] ℂ) {x} {y : H}
    (he : GeneralLinearGroup.map φ.toRingHom x.val = y.val) :
    GeneralLinearGroup.map φ.toRingHom (h.push R x).val = (p y).val := by
  refine (h.regular.subtype_val.evalModel_post h.rational h.source.defined φ x).symm.trans ?_
  rw [show modelPoints.post φ x = modelPoints.of ℚ y from Subtype.ext he]
  exact h.regular.subtype_val.evalModel_of h.rational h.source.defined y

variable [TopologicalSpace R] [IsTopologicalRing R]

private lemma continuous_eval (t : modelCoords ℚ (SetLike.coe H)) :
    Continuous (fun x : modelPoints ℚ (SetLike.coe H) R => modelPoints.eval (s := SetLike.coe H) x t) := by
  obtain ⟨P,rfl⟩ := modelCoords.surjective_subst ℚ _ t
  simp only [modelPoints.eval_subst]
  simp only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
  exact (MvPolynomial.map (algebraMap ℚ R) P).continuous_eval.comp
    (continuous_glEntries.comp continuous_subtype_val)

lemma continuous_push : Continuous (h.push R) := by
  refine Continuous.subtype_mk ((continuous_GL_iff _).mpr (fun i => ?_)) _
  change Continuous (fun x : modelPoints ℚ (SetLike.coe H) R =>
    glEntries (h.regular.subtype_val.evalModel h.rational h.source.defined x) i)
  simp only [Regular.evalModel, glEntries_map]
  exact continuous_eval (h.source.defined.modelCoordsEquiv.symm
    (glEntries (h.regular.subtype_val.rcoordGL h.rational) i))

end QSurjection

variable {Γ : Subgroup (GL n AF)} {p : H →* G} {p' : H' →* G}

lemma RationalCover.continuous_adelicMap (h : RationalCover p) : Continuous h.adelicMap :=
  continuous_subtype_val.comp h.surjection.continuous_push

lemma AdelicMatches.transfer
    {hp : RationalCover p} (h : AdelicMatches Γ hp)
    (hp' : RationalCover p') {e} (he : IsCoverIso p p' e) :
    AdelicMatches Γ hp' := by
  have hl : QSurjection e.toMonoidHom :=
    ⟨hp.surjection.source, he.regular, he.rational, e.surjective⟩
  have hr : QSurjection e.symm.toMonoidHom :=
    ⟨hp'.surjection.source, he.regular_symm, he.rational_symm, e.symm.surjective⟩
  let eqv : hp.defined.modelSubgroup AF ≃ₜ hp'.defined.modelSubgroup AF :=
    { toFun := hl.push AF
      invFun := hr.push AF
      left_inv := fun x => (hr.push_factor hl (.identity hp.surjection.source)
        e.symm_apply_apply x).trans (QSurjection.push_identity hl.source _)
      right_inv := fun x => (hl.push_factor hr (.identity hp'.surjection.source)
        e.apply_symm_apply x).trans (QSurjection.push_identity hr.source _)
      continuous_toFun := hl.continuous_push
      continuous_invFun := hr.continuous_push }
  obtain ⟨U,ho,hk,hc⟩ := h
  refine ⟨U.map (hl.push AF), eqv.isOpenMap _ ho, hk.image eqv.continuous, ?_⟩
  rwa [Subgroup.map_map, show hp'.adelicMap.comp (hl.push AF) = hp.adelicMap from
    MonoidHom.ext (fun x => congrArg Subtype.val
      (hp'.surjection.push_factor hl hp.surjection he.over x))]

lemma matches_identity_iff (hg : QConnected G)
    (hc : IsCompact (SetLike.coe Γ))
    (hle : SetLike.coe Γ ⊆ modelPoints ℚ (SetLike.coe G) AF) :
    AdelicMatches Γ (RationalCover.identity hg) ↔
      IsOpen {x : modelPoints ℚ G AF | x.val ∈ Γ} := by
  let A := hg.defined.modelSubgroup AF
  have he : (RationalCover.identity hg).adelicMap = A.subtype :=
    MonoidHom.ext (fun x => congrArg Subtype.val (QSurjection.push_identity hg x))
  unfold AdelicMatches
  rw [he]
  change _ ↔ IsOpen (SetLike.coe (Γ.subgroupOf A))
  constructor
  · rintro ⟨U,ho,hk,h⟩
    apply Subgroup.isOpen_of_mem_nhds
    have ev := (rel_germ hc.isClosed
      (show IsCompact (SetLike.coe (U.map A.subtype)) from hk.image continuous_subtype_val)).mp
        (Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mp h.1)
    filter_upwards [ho.mem_nhds (one_mem _),
      (continuous_subtype_val.tendsto (1 : A)).eventually ev] with x hx hx'
    exact hx' ⟨x,hx,rfl⟩
  · intro ho
    have eq : (Γ.subgroupOf A).map A.subtype = Γ := by
      rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left (show Γ ≤ A from hle)]
    refine ⟨_,ho, IsEmbedding.subtypeVal.isCompact_iff.mpr ?_, eq.symm ▸ ?_⟩
    · exact show IsCompact (SetLike.coe ((Γ.subgroupOf A).map A.subtype)) from eq.symm ▸ hc
    · exact .refl _

lemma AdelicMatches.eventually_lift {hp : RationalCover p} {hp' : RationalCover p'}
    (h : AdelicMatches Γ hp) (h' : AdelicMatches Γ hp') :
    ∀ᶠ x in 𝓝 1, ∃ y, hp'.adelicMap y = hp.adelicMap x := by
  obtain ⟨U,ho,hk,hU⟩ := h
  obtain ⟨V,_,hk',hV⟩ := h'
  have ku : IsCompact (SetLike.coe (U.map hp.adelicMap)) := hk.image hp.continuous_adelicMap
  have kv : IsCompact (SetLike.coe (V.map hp'.adelicMap)) := hk'.image hp'.continuous_adelicMap
  have ev := (comm_germ ku kv).mp (hU.symm.trans hV)
  have t := hp.continuous_adelicMap.tendsto 1
  rw [map_one] at t
  filter_upwards [ho.mem_nhds (one_mem _), t.eventually ev] with x hx hx'
  obtain ⟨y,_,ey⟩ := hx'.mp ⟨x,hx,rfl⟩
  exact ⟨y,ey⟩

/-- The key uniqueness lemma to be proved. -/
class AdelicUniqueness : Prop where
  iso {n : Type} [DecidableEq n] [Fintype n] {G : Subgroup (GL n ℂ)}
    {m : Type} [DecidableEq m] [Fintype m] {H : Subgroup (GL m ℂ)}
    {m' : Type} [DecidableEq m'] [Fintype m'] {H' : Subgroup (GL m' ℂ)}
    {Γ : Subgroup (GL n AF)} {p : H →* G} {p' : H' →* G}
    {hp : RationalCover p} {hp' : RationalCover p'} :
    AdelicMatches Γ hp → AdelicMatches Γ hp' → ∃ e, IsCoverIso p p' e

variable [AdelicUniqueness] {μ : ℂˣ → GL n ℂ}

lemma matches_iff_max (hp : IsMaxCover p μ) (h : AdelicMatches Γ hp.cover)
    (hp' : RationalCover p') :
    AdelicMatches Γ hp' ↔ IsMaxCover p' μ := by
  constructor
  · intro h'
    obtain ⟨_,he⟩ := AdelicUniqueness.iso h h'
    exact hp.transfer hp' he
  · intro h'
    obtain ⟨_,he⟩ := (hp.unique h').exists
    exact h.transfer hp' he

theorem characterization_of_match {d : ℕ} {H : Subgroup (GL (Fin d) ℂ)} {p : H →* G}
    (hp : IsMaxCover p μ) (h : AdelicMatches Γ hp.cover)
    (hc : IsCompact (SetLike.coe Γ))
    (hle : SetLike.coe Γ ⊆ modelPoints ℚ (SetLike.coe G) AF) :
    AdelicCharacterization G μ Γ where
  exists_cover := ⟨_,_,p,hp.cover,hp⟩
  matches_iff _ := matches_iff_max hp h
  unique _ _ := IsMaxCover.unique
  open_iff :=
    (matches_identity_iff hp.cover.surjection.target hc hle).symm.trans (matches_iff_max hp h _)

end OAI.NumberTheory.Transcendence.MumfordTate.J
