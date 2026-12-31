module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Rack
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Pad.PadExtend
public import OAI.NumberTheory.Langlands.DG.Post
import OAI.NumberTheory.Langlands.DG.PostH

/-!
# Positive observation and unary realization

The scan along any positive domain of a resolving curtain is fully faithful
on pairs with observable negative orthogonality. A diagram of such observations
lifts if it lifts row by row. None of the arguments here use choices of
transition equivalences of different positive presentations.

Here the outer category may be any small category, not necessarily linear.
`Room.fold` takes a partial diagram on the Pad satisfying positive
orthogonality, with the mild cleanliness condition that a mixed arrow acts by
zero unless the observation domain widens; the output is an ordinary functor
to enhanced diagrams. In `Aisle` the outer category is upgraded to a small
linear category and the output is itself enhanced.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open DG _root_.CategoryTheory Limits

variable {P A : Type} [SmallCategory P] [SmallCategory A]
  {D C : DGCat.{0}}

/-- Pairwise negative-Ext vanishing for observable values. -/
def Quiet (f g : P ⥤ D.Obj) : Prop :=
  ∀ x y, D.NoNeg (f.obj x) (g.obj y)

lemma Quiet.of_iso [Stable D] {f g f' g' : P ⥤ D.Obj}
    (q : Quiet f g) (i : f ≅ f') (j : g ≅ g') : Quiet f' g' :=
  fun x y => (q x y).of_iso (i.app x) (j.app y)

/-- Full faithfulness of observation on negative orthogonal pairs. -/
def QuietFF (E : A ⥤ P ⥤ D.Obj) : Prop :=
  ∀ ⦃x y⦄, Quiet (E.obj x) (E.obj y) →
    Function.Bijective (E.map (X := x) (Y := y))

lemma QuietFF.iso [Stable D] {E : A ⥤ P ⥤ D.Obj} (h : QuietFF E)
    {x y} (q : Quiet (E.obj x) (E.obj y)) (i : E.obj x ≅ E.obj y) :
    ∃ j : x ≅ y, E.map j.hom = i.hom := by
  obtain ⟨f, hf⟩ := (h q).surjective i.hom
  obtain ⟨g, hg⟩ := (h (q.of_iso i i.symm)).surjective i.inv
  refine ⟨⟨f,g,?_,?_⟩, hf⟩
  · apply (h (q.of_iso (.refl _) i.symm)).injective
    simp [hf,hg]
  · apply (h (q.of_iso i (.refl _))).injective
    simp [hf,hg]

section
variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]

lemma atGens_post (F : Enh (cpx S) D) (e : Enh D C) :
    (atGens _).obj (e.comp F) = (atGens _).obj F ⋙ e.h := by
  change cpx.ι _ ⋙ (e.comp F).h = _
  rw [DGCat.Obj.comp_h]
  rfl

lemma atGens_quietFF [MoritaLaw] [Stable D] :
    QuietFF (atGens (S := S) D) :=
  fun _ _ q => (cpx.control D).bijective q

end

namespace Curtain

variable {X : Type} [SmallCategory X] [Preadditive X] {K : Shape}
    (r : Curtain X K) (p : X → Prop)

/-- Realizability of positive data on a domain through an enhanced diagram. -/
def Possible (f : FullDom p ⥤ D.Obj) : Prop :=
  ∃ F, Nonempty ((r.on p D).obj F ≅ f)

lemma on_post (F : Diag K D) (e : Enh D C) :
    (r.on p C).obj (e.comp F) = (r.on p D).obj F ⋙ e.h := by
  change FullDom.inc _ ⋙ (r.view C).obj _ = _
  rw [view_comp]
  rfl

variable {r p}

lemma Possible.of_iso {f g : FullDom p ⥤ D.Obj} (h : r.Possible p f)
    (i : f ≅ g) : r.Possible p g := by
  obtain ⟨F, ⟨a⟩⟩ := h
  exact ⟨F, ⟨a ≪≫ i⟩⟩

lemma Possible.additive {f : FullDom p ⥤ D.Obj} (h : r.Possible p f) :
    f.Additive := by
  obtain ⟨F, ⟨a⟩⟩ := h
  change FullDom.inc _ ⋙ (r.view D).obj F ≅ f at a
  exact Functor.additive_of_iso a

variable [Linear ℚ X] [Stable D]

lemma Resolves.quietFF (v : r.Resolves p) :
    QuietFF (r.on p D) := by
  obtain ⟨_, h⟩ := v
  exact fun _ _ q => (h D).bijective fun x y hx hy => q ⟨x,hx⟩ ⟨y,hy⟩

lemma Resolves.noNeg (v : r.Resolves p) {F G : Diag K D}
    (q : Quiet ((r.on p D).obj F) ((r.on p D).obj G)) :
    (K ⤇ D).NoNeg F G := by
  obtain ⟨_, h⟩ := v
  exact (h D).noNeg fun x y hx hy => q ⟨x,hx⟩ ⟨y,hy⟩

lemma Resolves.zero (v : r.Resolves p) {F : Diag K D}
    (h : ∀ x, p x → IsZero (F.ob (r.vertex x))) : IsZero F := by
  have h' (x : FullDom p) : IsZero (((r.on p D).obj F).obj x) := h x.val x.ok
  have q : Quiet ((r.on p D).obj F) ((r.on p D).obj F) := by
    intro x y
    exact (D.noNeg_shift).2 (fun _ _ => ⟨(h' x).eq_of_src⟩)
  refine (IsZero.iff_id_eq_zero _).2 ((v.quietFF q).injective ?_)
  exact NatTrans.ext (funext fun x => (h' x).eq_of_src _ _)

lemma Says.kills_iff [MoritaLaw] {rel : (cpx (FullDom p)).Obj → Prop}
    (h : r.Says p rel D) {f : FullDom p ⥤ D.Obj}
    (q : Quiet f f) {F : Enh (cpx (FullDom p)) D}
    (i : (atGens D).obj F ≅ f) :
    r.Possible p f ↔ ∀ U, rel U → IsZero (F.ob U) := by
  rw [Possible, h.realize]
  refine ⟨?_, fun g => ⟨F, ⟨i⟩, g⟩⟩
  rintro ⟨G, ⟨j⟩, g⟩ U hU
  change ((atGens D).obj G) ≅ f at j
  obtain ⟨k, _⟩ := atGens_quietFF.iso (q.of_iso i.symm j.symm) (i ≪≫ j.symm)
  exact (g U hU).of_iso ((vert D U).h.mapIso k)

/-- Realizability can be checked after any detecting family of
postcompositions, if positive orthogonality holds throughout. -/
lemma Resolves.of_detect [MoritaLaw] (v : r.Resolves p)
    {f : FullDom p ⥤ D.Obj} (ad : f.Additive) (q : Quiet f f)
    {I : Type} [Stable C] (e : I → Enh D C)
    (detect : ∀ U, (∀ i, IsZero ((e i).ob U)) → IsZero U)
    (qui : ∀ i, Quiet (f ⋙ (e i).h) (f ⋙ (e i).h))
    (ps : ∀ i, r.Possible p (f ⋙ (e i).h)) : r.Possible p f := by
  obtain ⟨_, h⟩ := v
  obtain ⟨F, eqF⟩ := cpx.enhance f q
  change (atGens D).obj F = _ at eqF
  refine ((h D).kills_iff q (eqToIso eqF)).2 fun U hU => detect _ fun i => ?_
  have k : (atGens C).obj ((e i).comp F) = f ⋙ (e i).h := by rw [atGens_post, eqF]
  exact ((h C).kills_iff (qui i) (eqToIso k)).1 (ps i) U hU

end Curtain

namespace Curtain

variable {X S : Type} [SmallCategory S] [SmallCategory X] [Preadditive X]
    {K : Shape} (r : Curtain X K) (d : S → X → Prop)

/-- Observe a family of enhanced diagrams on its positive domain. -/
abbrev survey (D : DGCat.{0}) :
    (S ⥤ Diag K D) ⥤ Pad d ⥤ D.Obj :=
  Pad.render d (r.view D)

lemma survey_row (g : S ⥤ Diag K D) (s : S) :
    Pad.row d s ⋙ (r.survey d D).obj g = (r.on (d s) D).obj (g.obj s) :=
  CategoryTheory.Functor.ext (fun _ => rfl) (by
    intro x y f
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Pad.asPad_row _ _ x.ok y.ok _)

variable [Linear ℚ X]

/-- Domains admit common resolving subdomains at any finitely many indices. -/
def Room : Prop :=
  ∃ l, r.High l ∧ ∀ s, ∀ᶠ x in l, d s x

namespace Room

variable {d r} (v : r.Room d)
include v

omit [SmallCategory S] in
lemma resolves (s : S) : r.Resolves (d s) := by
  obtain ⟨l,h,k⟩ := v
  exact h _ (k s)

omit [SmallCategory S] in
lemma two (s t : S) : r.Resolves (fun x => d s x ∧ d t x) := by
  obtain ⟨l,h,k⟩ := v
  exact h _ ((k s).and (k t))

variable [Stable D] {F G : S ⥤ Diag K D}
    (q : Quiet ((r.survey d D).obj F) ((r.survey d D).obj G))

include q in
lemma quiet : Quiet F G :=
  fun s t => (v.two s t).noNeg fun a b => q ⟨s,a.val,a.ok.1⟩ ⟨t,b.val,b.ok.2⟩

lemma quietFF : QuietFF (r.survey d D) := by
  intro g h n
  exact Pad.bijective_render g h
    (fun s => (v.resolves s).quietFF (fun a b => n ⟨s,a.val,a.ok⟩ ⟨s,b.val,b.ok⟩))
    (fun s t => (v.two s t).quietFF (fun a b => n ⟨s,a.val,a.ok.1⟩ ⟨t,b.val,b.ok.2⟩))

/-- Fold positive Pad-data into a family of diagrams. -/
lemma fold {f : Pad d ⥤ D.Obj} (n : Quiet f f) (c : Pad.Clean f)
    (p : ∀ s, r.Possible (d s) (Pad.row d s ⋙ f)) :
    ∃ F, Nonempty ((r.survey d D).obj F ≅ f) := by
  let R : Pad.Rows f (r.view D) :=
    ⟨fun s => (p s).choose, fun s => (p s).choose_spec.some⟩

  have qr (a b : Pad d) :
      D.NoNeg (((r.view D).obj (R.obj a.s)).obj a.x)
        (((r.view D).obj (R.obj b.s)).obj b.x) :=
    (n a b).of_iso (R.app a).symm (R.app b).symm
  have full : R.Full := by
    constructor
    · intro s t
      exact (v.two s t).quietFF fun a b => qr ⟨s,a.val,a.ok.1⟩ ⟨t,b.val,b.ok.2⟩
    · intro s t u
      obtain ⟨_,h,k⟩ := v
      exact (h _ ((k s).and ((k t).and (k u)))).quietFF
        fun a b => qr ⟨s,a.val,a.ok.1⟩ ⟨u,b.val,b.ok.2.2⟩
  exact ⟨_,⟨R.rendered full c⟩⟩

end Room

omit [Linear ℚ X] in
lemma survey_col_map (F : S ⥤ Diag K D) (x : X)
    {a b : FullDom (fun s => d s x)} (u : a ⟶ b) :
    (Pad.col d x ⋙ (r.survey d D).obj F).map u =
      atV (F.map (X := a.val) (Y := b.val) u) (r.vertex x) := by
  exact (Pad.asPad_col _ F a.ok b.ok u).trans (view_app ..)

omit [Linear ℚ X] in
lemma survey_col (F : S ⥤ Diag K D) (x : X) :
    Pad.col d x ⋙ (r.survey d D).obj F =
      FullDom.inc _ ⋙ F ⋙ (vert D (r.vertex x)).h :=
  CategoryTheory.Functor.ext (fun _ => rfl) (by
    intro a b u
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact survey_col_map ..)

variable {r d}

omit [Linear ℚ X] in
lemma col_additive [Preadditive S] (F : S ⥤ Diag K D) [F.Additive] (x : X) :
    (Pad.col d x ⋙ (r.survey d D).obj F).Additive := by
  rw [survey_col]
  infer_instance

lemma Room.map_sum [Stable D] (v : r.Room d) {F : S ⥤ Diag K D}
    (n : Quiet ((r.survey d D).obj F) ((r.survey d D).obj F))
    {s t : S} (u g h : s ⟶ t)
    (k : ∀ (x : X) (hs : d s x) (ht : d t x),
      let map := fun a =>
        (Pad.col d x ⋙ (r.survey d D).obj F).map (X := ⟨s,hs⟩) (Y := ⟨t,ht⟩) a
      map u = map g + map h) :
    F.map u = F.map g + F.map h := by
  apply ((v.two s t).quietFF (x := F.obj s) (y := F.obj t)
      (fun a b => n ⟨s,a.val,a.ok.1⟩ ⟨t,b.val,b.ok.2⟩)).injective
  refine NatTrans.ext (funext fun x => ?_)
  change ((r.view D).map _).app x.val = ((r.view D).map _).app x.val
  rw [Functor.map_add, NatTrans.app_add, view_app, view_app, view_app]
  have z := k x.val x.ok.1 x.ok.2
  simp only [survey_col_map] at z
  exact z

lemma Room.additive [Stable D] [Preadditive S] (v : r.Room d) {F : S ⥤ Diag K D}
    (n : Quiet ((r.survey d D).obj F) ((r.survey d D).obj F))
    (ad : ∀ x, (Pad.col d x ⋙ (r.survey d D).obj F).Additive) : F.Additive where
  map_add := by
    intro s t g h
    apply v.map_sum n
    intro x hs ht
    exact (Pad.col d x ⋙ _).map_add (X := ⟨s,hs⟩) (Y := ⟨t,ht⟩) (f := g) (g := h)

omit [Linear ℚ X] in
lemma view_post_map (r : Curtain X K) (F : Diag K D)
    (e : Enh D C) {x y} (g : x ⟶ y) :
    ((r.view C).obj ((e.post K).h.obj F)).map g =
      e.h.map (((r.view D).obj F).map g) := by
  exact eq_of_heq <| show (((r.view C).obj (e.comp F)).map g ≍
    ((r.view D).obj F ⋙ e.h).map g) from by rw [view_comp]

omit [Linear ℚ X] in
lemma survey_step (r : Curtain X K) (F : S ⥤ Diag K D) {a b : Pad d} (u : a ⟶ b) :
    ((r.survey d D).obj F).map u =
      atV (F.map u.s) (r.vertex a.x) ≫ ((r.view D).obj (F.obj b.s)).map u.x :=
  congrArg (· ≫ _) (r.view_app _ _)

omit [Linear ℚ X] in
lemma survey_post (r : Curtain X K) (F : S ⥤ Diag K D) (e : Enh D C) :
    (r.survey d C).obj (F ⋙ (e.post K).h) = (r.survey d D).obj F ⋙ e.h := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b u
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change _ = e.h.map (((r.survey d D).obj F).map u)
  have h := atV_post_enh e (F.map u.s) (r.vertex a.x)
  have k := r.view_post_map (F.obj b.s) e u.x
  refine (r.survey_step (F ⋙ (e.post K).h) u).trans (Eq.trans ?_
    (congrArg e.h.map (r.survey_step F u).symm))
  refine Eq.trans ?_ (e.h.map_comp _ _).symm
  have m := congrArg₂ (fun f g => f ≫ g) h k
  exact m

end Curtain

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
