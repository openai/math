module

public import OAI.NumberTheory.Langlands.PaletteImage

/-!
# Diagonal and top realization

To state the topological isomorphism we use “R realizes the top filtration”:
a signed homomorphism from R into RingH identifies each graded piece with the top,
and the topology via this identification is the quotient topology of the map
from the space of last-term sections. Thus R itself serves as the top filtration
ring with its topology.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Hyper CategoryTheory

variable {A : Arena} {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module ℂ L]
  (P : Palette A L) (T : Trial ℂ C L)
  {W : Submodule ℂ L} {R : Arena} {p : A.Hom R}
variable {P T} (h : P.Input T J W p)

open Topology

lemma quotient_of_section {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} {s : Y → X} (hp : Continuous p) (hs : Continuous s)
    (e : ∀ y, p (s y) = y) : IsQuotientMap p :=
  .of_comp hs hp ((show p ∘ s = id from funext e).symm ▸ IsQuotientMap.id)

namespace Palette

variable (P)

lemma diagonal_mark (g : T.Good J) (l) :
    (P.stage T).mark g l ∈ (P.stage T).diagonal J := by
  exact P.slot.stage_diagonal_mark A.relation g l

lemma top_iff (w : Whole J) (i) :
    ∀ x, x ∈ (P.stage T).top J i ↔ ∃ y, A.gr.Homog i y ∧ (P.stage T).base J y = x := by
  exact P.slot.stage_top A.relation w i

variable {P} (w : Whole J)

/-- Via the connectivity hypothesis the source of the top filtration map
(H of last term) in matching degree really is the space `A.gr.piece i`, and its
map to RingH is `(P.stage T).base`. See `Labelled.top_param`, `Labelled.top_iff`
(and unseal the stage via `stage_eq`).
We say that R realizes the top filtration (with quotient topology) via f when
the following hold. -/
structure Realizes (w : Whole J) (p : A.Hom R) (f : R.signed.Hom ((P.stage T).ambient J)) : Prop where
  rep (x) : f (p x) = (P.stage T).base J x
  quotient : IsQuotientMap p
  quotient_grade (i) : IsQuotientMap (p.grade i)
  injective : Function.Injective f
  top (i x) : x ∈ (P.stage T).top J i ↔ ∃ y, R.gr.Homog i y ∧ f y = x
  diagonal (x) : f x ∈ (P.stage T).diagonal J

namespace Input

include w

lemma diagonal_image (x) : h.image x ∈ (P.stage T).diagonal J := by
  obtain ⟨x,rfl⟩ := h.surj x
  rw [h.image_p]
  exact P.slot.stage_diagonal_base A.relation w x

lemma top_iff (i x) :
    x ∈ (P.stage T).top J i ↔ ∃ y, R.gr.Homog i y ∧ h.image y = x := by
  refine (P.top_iff w i x).trans ?_
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,p.homog hy,h.image_p y⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨y,hy',rfl⟩ := Arena.SHom.lift_homog h.surj hy
    exact ⟨_,hy',(h.image_p y).symm⟩

lemma diagonal_poly {U : Type} [AddCommGroup U] [Module ℂ U] (l : U →ₗ[ℂ] L) (x) :
    h.poly l x ∈ (P.stage T).diagonal J := by
  induction x using Free.induction R.signed (.pure _ U 2) with
  | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | base x =>
    change h.poly l (Poly.C _ _ x) ∈ _
    rw [poly_C]
    exact h.diagonal_image w x
  | gen x =>
    change h.poly l (Poly.X _ x) ∈ _
    rw [poly_X]
    exact P.diagonal_mark _ _

variable [SplitResult]

theorem realizes : Realizes w p h.image where
  rep := h.image_p
  quotient :=
    let r := h.presents.some
    quotient_of_section (map_continuous p) r.sectionL.continuous r.split
  quotient_grade i := by
    obtain ⟨r⟩ := h.presents
    let s := (A.gr.coord i).comp (r.sectionL.comp (Submodule.subtypeL (R.gr.piece i)))
    refine quotient_of_section (p.grade i).continuous s.continuous fun y => Subtype.ext ?_
    change p (A.gr.proj i (r.sectionL y.val)) = _
    rw [← p.proj,r.split, (R.gr.mem_piece.mp y.prop).proj_self]
  injective := h.injective_image
  top := h.top_iff w
  diagonal := h.diagonal_image w

theorem nil_top_iff (l) :
    IsNilpotent ((P.stage T).mark h.good l) ↔ (P.stage T).mark h.good l ∈ (P.stage T).top J 2 := by
  rw [h.nil_iff,h.top_iff w]
  exact ⟨fun ⟨x,e⟩ => ⟨_,p.homog x.prop,(h.mark_eq e).symm⟩,
    fun ⟨y,_,e⟩ => let ⟨x,hx,_⟩ := (h.match_iff l y).mp e.symm; ⟨x,hx⟩⟩

end Input
end Palette
end OAI.NumberTheory.Langlands
