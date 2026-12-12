import OAI.Topology.PrismDescent.Shrinking
import OAI.Topology.PrismDescent.SmallPlots

/-!
Families of labeled subplots admit common refinements. Finality of the projection allows descent to
the underlying plots.
-/

/-! ## Total category of labels over prisms -/

namespace OAI.Topology.PrismDescent.LabelSystem

noncomputable section

open _root_.CategoryTheory Opposite Simplicial
open OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

variable {X : Plots} (F : LabelSystem X)

structure Total where
  dom : Prism
  label : F.Label dom

instance : SmallCategory F.Total where
  Hom x y := {r : y.dom ⟶ x.dom // F.rel (F.labels.map r.op x.label) y.label}
  id x := ⟨𝟙 _, by rw [op_id, F.labels.map_id_apply]; exact F.refl x.label⟩
  comp f g := ⟨g.val ≫ f.val, by
    rw [op_comp, F.labels.map_comp_apply]
    exact F.trans (F.mono g.val f.prop) g.prop⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def proj : F.Total ⥤ X.Elements where
  obj x := X.elementsMk (op x.dom) (F.over.app _ x.label)
  map {_ _} f := ⟨f.val.op, (F.over.naturality_apply _ _).symm.trans (F.same f.prop)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Projection to the first label. -/
def first : F.flags.Elements ⥤ F.Total where
  obj x := ⟨x.1.2.unop, x.2.val 0⟩
  map {x y} f := ⟨f.hom.2.unop, by
    change F.rel _ (y.2.val 0)
    have e := congrFun (congrArg Subtype.val f.map_val) 0
    rw [← e]
    exact F.mono f.hom.2.unop (x.2.prop _ _ (Fin.zero_le _))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma first_proj : F.first ⋙ F.proj = mapElements (Y := X) base F.aug := rfl

namespace Prepend

private def addN (n : SimplexCategory) := ⦋n.len+1⦌

open SimplexCategory in
private def shift {m n : SimplexCategory} (f : m ⟶ n) : addN m ⟶ addN n :=
  Hom.mk ⟨Fin.cases 0 (fun i => (f i).succ), by
    intro i j
    induction i using Fin.cases with
    | zero => exact fun _ => Fin.zero_le _
    | succ i =>
      induction j using Fin.cases with
      | zero => intro h; exact False.elim ((Fin.succ_pos i).not_ge h)
      | succ j =>
        exact fun h => Fin.succ_le_succ_iff.mpr (f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h))⟩

open SimplexCategory in
private def tail (n : SimplexCategory) : n ⟶ addN n :=
  Hom.mk ⟨Fin.succ, fun _ _ => Fin.succ_le_succ_iff.mpr⟩

private def firstVertex (n : SimplexCategory) : ⦋0⦌ ⟶ addN n :=
  SimplexCategory.const _ _ 0

variable {F} {a : F.Total}
local notation "C" => StructuredArrow a F.first

private abbrev dom (x : C) := x.right.1.2.unop

private abbrev n (x : C) := x.right.1.1.unop

private abbrev label (x : C) := F.labels.map x.hom.val.op a.label

private abbrev base {x y : C} (f : x ⟶ y) : dom y ⟶ dom x := f.right.hom.2.unop

private abbrev simplexMap {x y : C} (f : x ⟶ y) : n y ⟶ n x := f.right.hom.1.unop

private def objMk {P : Prism} (r : P ⟶ a.dom) (k : SimplexCategory)
    (b : F.Flag P k.len) (h : F.rel (F.labels.map r.op a.label) (b.val 0)) : C :=
  ⟨⟨⟨⟩⟩, F.flags.elementsMk (op k, op P) b, ⟨r, h⟩⟩

private def homMk {x y : C} (p : dom y ⟶ dom x) (e : n y ⟶ n x)
    (h : ∀ i, F.labels.map p.op (x.right.2.val (e i)) = y.right.2.val i)
    (w : p ≫ x.hom.val = y.hom.val) :
    x ⟶ y :=
  StructuredArrow.homMk
    ⟨(e.op, p.op), Subtype.ext (funext h)⟩
    (Subtype.ext w)

private theorem compat {x y : C} (f : x ⟶ y) :
    Prepend.base f ≫ x.hom.val = y.hom.val :=
  congrArg Subtype.val (StructuredArrow.w f)

private theorem map_label {x y : C} (f : x ⟶ y) :
    F.labels.map (Prepend.base f).op (label x) = label y := by
  unfold label
  rw [← compat f, op_comp, F.labels.map_comp_apply]
  rfl

private theorem ext {x y : C} {f g : x ⟶ y} (p : Prepend.base f = Prepend.base g)
    (e : ∀ i, simplexMap f i = simplexMap g i) : f = g := by
  have he : simplexMap f = simplexMap g := ConcreteCategory.hom_ext _ _ e
  exact StructuredArrow.hom_ext _ _ (CategoryTheory.Functor.Elements.Hom.ext (Prod.hom_ext
    (congrArg Quiver.Hom.op he) (congrArg Quiver.Hom.op p)))

private def one {P : Prism} (r : P ⟶ a.dom) : C :=
  objMk r ⦋0⦌ ⟨fun _ => _, fun _ _ _ => F.refl _⟩ (F.refl _)

variable (a) in
private def single : C ⥤ C where
  obj x := one x.hom.val
  map {x y} f := homMk (Prepend.base (x := x) (y := y) f) (𝟙 _) (fun _ => map_label f) (compat f)
  map_id _ := ext rfl (fun _ => rfl)
  map_comp _ _ := ext rfl (fun _ => rfl)

private def addObj (x : C) : C :=
  objMk x.hom.val (addN (n x)) ⟨Fin.cases (label x) x.right.2.val, by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact fun _ => F.refl (label x)
      | succ j => exact fun _ => F.trans x.hom.prop (x.right.2.prop 0 j (Fin.zero_le _))
    | succ i =>
      induction j using Fin.cases with
      | zero => intro h; exact False.elim ((Fin.succ_pos i).not_ge h)
      | succ j => exact fun h => x.right.2.prop i j (Fin.succ_le_succ_iff.mp h)⟩ (F.refl _)

variable (a)

private def add : C ⥤ C where
  obj := addObj
  map {x y} f := homMk (Prepend.base (x := x) (y := y) f) (shift (simplexMap (x := x) (y := y) f)) (by
    intro i
    induction i using Fin.cases with
    | zero => exact map_label f
    | succ i =>
      have eqn := congrArg Subtype.val f.right.map_val
      exact congrFun eqn i) (compat f)
  map_id _ := ext rfl (by
    intro i; induction i using Fin.cases <;> rfl)
  map_comp _ _ := ext rfl (by
    intro i; induction i using Fin.cases <;> rfl)

private def skip : add a ⟶ 𝟭 C where
  app x := homMk (𝟙 _) (tail (n x))
    (fun i => F.labels.map_id_apply _ (x.right.2.val i)) rfl
  naturality _ _ f := ext (Eq.refl (Prepend.base f)) (fun i => Eq.refl ((simplexMap f i).succ))

private def head : add a ⟶ single a where
  app x := homMk (𝟙 _) (firstVertex (n x))
    (fun _ => F.labels.map_id_apply _ (label x)) rfl
  naturality x y f := ext (Eq.refl (Prepend.base f)) (fun _ => by
    change shift (simplexMap f) (0 : Fin ((addN (n y)).len+1)) =
      (0 : Fin ((addN (n x)).len+1))
    rfl)

private def point : C := one (𝟙 _)

private def toSingle : (Functor.const C).obj (point a) ⟶ single a where
  app x := homMk x.hom.val (𝟙 _) (by
    intro i
    change F.labels.map _ (F.labels.map (𝟙 _) _) = _
    rw [F.labels.map_id_apply]
    rfl) rfl
  naturality _ _ f := ext (compat f).symm (fun i => Eq.refl i)

end Prepend

theorem uFinal_first : HomotopyFinal F.first := fun a =>
  .zigzag ((Zigzag.of_hom (Prepend.skip a)).symm.trans <|
    (Zigzag.of_hom (Prepend.head a)).trans (Zigzag.of_hom (Prepend.toSingle a)).symm)

theorem matches_iff :
    DiscreteHocolimEquiv (Y := X) base F.aug ↔ WeakEq (nerveMap F.proj) := by
  rw [hocolimEquivD_iff, ← first_proj]
  change WeakEq (nerveMap F.first ≫ nerveMap F.proj) ↔ _
  exact F.uFinal_first.nerve_weakEq.right

end

end OAI.Topology.PrismDescent.LabelSystem

/-! ## Descent on prisms -/

namespace OAI.Topology.PrismDescent

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits Opposite
open OAI.CategoryTheory.DG Set

set_option backward.isDefEq.respectTransparency false

variable {X Y : Plots} {P Q R : Prism}

/-! ## Subdivision -/

private def subplots (f : X ⟶ Y) (y : Y.Elements) :
    Collection y.1.unop where
  has r := InImage f _ (Y.map r.op y.2)

private def plotOver (f : X ⟶ Y) (y : Y.Elements) :
    StructuredArrow y (inImage f).ι ⥤ (subplots f y).PlotOver where
  obj z := ⟨_, z.hom.hom.unop, show InImage f _ (Y.map z.hom.hom y.2) from by
    rw [z.hom.map_val]; exact z.right.property⟩
  map g := ⟨((inImage f).ι.map g.right).hom.unop, by
    have h := congrArg Functor.Elements.Hom.hom (StructuredArrow.w g)
    exact congrArg Quiver.Hom.unop h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem plotOver_equiv (f : X ⟶ Y) (y : Y.Elements) :
    (plotOver f y).IsEquivalence := by
  let p := inImage f
  have : (plotOver f y).Full := by
    constructor
    intro z t g
    let r : (p.ι.obj z.right).1 ⟶ (p.ι.obj t.right).1 := g.val.op
    have w : z.hom.hom ≫ r = t.hom.hom := congrArg Quiver.Hom.op g.prop
    have hr : Y.map r z.right.obj.2 = t.right.obj.2 :=
      calc Y.map r _ = Y.map r (Y.map z.hom.hom y.2) :=
             congrArg (Y.map r) z.hom.map_val.symm
           _ = _ := by rw [← Y.map_comp_apply, w]; exact t.hom.map_val
    exact ⟨StructuredArrow.homMk ⟨⟨r, hr⟩⟩ (Functor.Elements.hom_ext w), rfl⟩
  have : (plotOver f y).Faithful := by
    constructor
    intro z t g g' h
    have e := congrArg Subtype.val h
    exact StructuredArrow.hom_ext _ _
      (p.ι.map_injective (Functor.Elements.hom_ext (congrArg Quiver.Hom.op e)))
  have : (plotOver f y).EssSurj := by
    constructor
    intro b
    let x : (inImage f).FullSubcategory :=
      ⟨Y.elementsMk (op b.dom) (Y.map b.map.op y.2), b.ok⟩
    exact ⟨StructuredArrow.mk (Y := x) ⟨b.map.op, rfl⟩, ⟨Iso.refl _⟩⟩
  exact {}

theorem subdivision_resolves (f : X ⟶ Y)
    (inj : ∀ P : Prism, Function.Injective (f.app (op P)))
    (h : Subdivides f) : Resolves f := by
  apply resolves_inImage f inj
  apply HomotopyFinal.nerve_weakEq
  intro y
  have := plotOver_equiv f y
  have hy : (subplots f y).Local := h _ _
  exact (aspheric_iff_of_equivalence (plotOver f y).asEquivalence).mpr hy.aspheric

namespace LabelSystem

variable (F : LabelSystem X)

private abbrev backwards : Shape ⥤ Shape :=
  SimplexCategory.rev.op.prod (𝟭 _)

private def reverse : F.flags ⟶ backwards ⋙ F.dual.flags where
  app _ := ↾fun a => ⟨fun i => a.val i.rev,
    fun _ _ h => a.prop _ _ (Fin.rev_le_rev.mpr h)⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun a =>
    Subtype.ext (funext fun i => by
      change F.labels.map f.2 (a.val (f.1.unop i.rev)) =
        F.labels.map f.2 (a.val ((f.1.unop i.rev).rev.rev))
      rw [Fin.rev_rev])

private lemma reverse_iso : IsIso (reverse F) := by
  have h (i) : IsIso ((reverse F).app i) := by
    rw [isIso_iff_bijective]
    let back := (reverse F.dual).app i
    have l : Function.LeftInverse back ((reverse F).app i) := fun a =>
      Subtype.ext (funext fun j => congrArg a.val (Fin.rev_rev j))
    have r : Function.RightInverse back ((reverse F).app i) := fun a =>
      Subtype.ext (funext fun j => congrArg a.val (Fin.rev_rev j))
    exact ⟨l.injective, r.surjective⟩
  exact NatIso.isIso_of_isIso_app _

theorem dual_match_iff :
    DiscreteHocolimEquiv (Y := X) base F.dual.aug ↔ DiscreteHocolimEquiv (Y := X) base F.aug := by
  have := reverse_iso F
  have : backwards.IsEquivalence :=
    (SimplexCategory.revEquivalence.op.prod CategoryTheory.Equivalence.refl).isEquivalence_functor
  have w : DiscreteHocolimEquiv backwards (reverse F) :=
    DiscreteHocolimEquiv.of_preservesHocolim _ (PreservesHocolim.of_adjunction backwards.asEquivalence.symm.toAdjunction _)

  have eqn : reverse F ≫ Functor.whiskerLeft backwards F.dual.aug = F.aug :=
    NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun a =>
      (F.aug_app i a (Fin.rev 0)).symm)
  rw [← w.then_iff, eqn]
  rfl

/-! ## The refinement categories -/

private abbrev restrict (r : Q ⟶ P) (a : F.Label P) : F.Label Q :=
  F.labels.map r.op a

variable (x : X.obj (op P)) (L : List (F.Label P))

private def valid : Prop :=
  ∀ a ∈ L, F.over.app _ a = x

private def refines (r : Q ⟶ P) (b : F.Label Q) : Prop :=
  F.over.app _ b = X.map r.op x ∧
    ∀ a ∈ L, F.rel (restrict F r a) b

private abbrev joint : Prop :=
  ∃ b, refines F x L (𝟙 _) b

private def plotsOver : Collection P where
  has r := ∃ b, refines F x L r b

private structure Refinement where
  dom : Prism
  map : dom ⟶ P
  label : F.Label dom
  ok : refines F x L map label

private theorem restrict_id (a : F.Label P) :
    restrict F (𝟙 _) a = a :=
  F.labels.map_id_apply _ a

private theorem restrict_comp (s : R ⟶ Q) (r : Q ⟶ P) (a : F.Label P) :
    restrict F (s ≫ r) a = restrict F s (restrict F r a) :=
  F.labels.map_comp_apply r.op s.op a

local instance : SmallCategory (Refinement F x L) where
  Hom a b := {s : b.dom ⟶ a.dom // s ≫ a.map = b.map ∧
    F.rel (restrict F s a.label) b.label}
  id a := ⟨𝟙 _, rfl, by rw [restrict_id]; exact F.refl _⟩
  comp f g := ⟨g.val ≫ f.val, by rw [assoc, f.prop.1, g.prop.1],
    by rw [restrict_comp]; exact F.trans (F.mono g.val f.prop.2) g.prop.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace Refinement

private def forget : Refinement F x L ⥤ (plotsOver F x L).PlotOver where
  obj a := ⟨_, a.map, a.label, a.ok⟩
  map f := ⟨f.val, f.prop.1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem valid_restrict (r : Q ⟶ P) (h : valid F x L) :
    valid F (X.map r.op x) (L.map (restrict F r)) := by
  intro _ h'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h'
  unfold restrict
  rw [F.over.naturality_apply, h a ha]

private theorem over_comp (s : R ⟶ Q) (r : Q ⟶ P) :
    X.map (s ≫ r).op x = X.map s.op (X.map r.op x) :=
  X.map_comp_apply r.op s.op x

private theorem tail_iff (s : R ⟶ Q) (r : Q ⟶ P) (b : F.Label R) :
    refines F (X.map r.op x) (L.map (restrict F r)) s b ↔
      refines F x L (s ≫ r) b := by
  simp only [refines, over_comp, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

private abbrev Slice (p : (plotsOver F x L).PlotOver) :=
  Refinement F (X.map p.map.op x) (L.map (restrict F p.map))

private def forgetTail (p : (plotsOver F x L).PlotOver) :
    StructuredArrow p (forget F x L) ⥤ Slice F x L p where
  obj a :=
    ⟨_, a.hom.val, a.right.label,
      (tail_iff ..).mpr (by rw [a.hom.prop]; exact a.right.ok)⟩
  map f := ⟨f.right.val, congrArg Subtype.val (StructuredArrow.w f), f.right.prop.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma tails_law {s t : Prism} (r : Q ⟶ P) (a : s ⟶ P) (b : t ⟶ P)
    (u : s ⟶ Q) (v : t ⟶ Q) (f : t ⟶ s)
    (h : u ≫ r = a) (k : v ≫ r = b) (l : f ≫ u = v) :
    f ≫ a = b := by rw [← h, ← assoc, l, k]

private theorem forgetTail_equivalence (p : (plotsOver F x L).PlotOver) :
    (forgetTail F x L p).IsEquivalence := by
  have : (forgetTail F x L p).Full := by
    constructor
    intro a b f
    exact ⟨StructuredArrow.homMk ⟨f.val,
      tails_law _ _ _ _ _ _ a.hom.prop b.hom.prop f.prop.1, f.prop.2⟩
      (Subtype.ext f.prop.1), rfl⟩
  have : (forgetTail F x L p).Faithful := by
    constructor
    intro a b f g h
    have e := congrArg Subtype.val h
    exact StructuredArrow.hom_ext _ _ (Subtype.ext e)
  have : (forgetTail F x L p).EssSurj := by
    constructor
    intro s
    let a : Refinement F x L :=
      ⟨_, s.map ≫ p.map, _, (tail_iff ..).mp s.ok⟩
    exact ⟨StructuredArrow.mk (Y := a) ⟨s.map, rfl⟩, ⟨Iso.refl _⟩⟩
  exact {}

variable (c : F.Label P)

private lemma valid_cons (h : valid F x L) (hc : F.over.app _ c = x) :
    valid F x (c :: L) := by
  simpa only [valid, List.forall_mem_cons] using And.intro hc h

private lemma cons_iff (r : Q ⟶ P) (b : F.Label Q) :
    refines F x (c :: L) r b ↔
      refines F x L r b ∧ F.rel (restrict F r c) b := by
  rw [refines, refines, List.forall_mem_cons]
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩,
    fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

private def drop : Refinement F x (c :: L) ⥤ Refinement F x L where
  obj s := ⟨_, s.map, s.label, ((cons_iff ..).mp s.ok).1⟩
  map f := ⟨f.val, f.prop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem cons_aspheric (hc : refines F x L (𝟙 _) c) :
    Aspheric (Refinement F x (c :: L)) := by
  let init : Refinement F x (c :: L) :=
    ⟨P, 𝟙 _, c, (cons_iff ..).mpr
      ⟨hc, by rw [restrict_id]; exact F.refl _⟩⟩
  refine .isInitial (i := init) (IsInitial.ofUniqueHom
    (fun s => ⟨s.map, rfl, ((cons_iff ..).mp s.ok).2⟩)
    (fun _ f => Subtype.ext f.prop.1))

private abbrev More (s : Refinement F x L) :=
  Refinement F (X.map s.map.op x) (s.label :: (c :: L).map (restrict F s.map))

private def dropTail (s : Refinement F x L) :
    StructuredArrow s (drop F x L c) ⥤ More F x L c s where
  obj a :=
    ⟨_, a.hom.val, a.right.label,
      (cons_iff ..).mpr ⟨(tail_iff ..).mpr
        (by rw [a.hom.prop.1]; exact a.right.ok), a.hom.prop.2⟩⟩
  map f := ⟨f.right.val, congrArg Subtype.val (StructuredArrow.w f), f.right.prop.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem dropTail_equivalence (s : Refinement F x L) :
    (dropTail F x L c s).IsEquivalence := by
  have : (dropTail F x L c s).Full := by
    constructor
    intro a b f
    exact ⟨StructuredArrow.homMk ⟨f.val,
      tails_law _ _ _ _ _ _ a.hom.prop.1 b.hom.prop.1 f.prop.1, f.prop.2⟩
      (Subtype.ext f.prop.1), rfl⟩
  have : (dropTail F x L c s).Faithful := by
    constructor
    intro a b f g h
    have e := congrArg Subtype.val h
    exact StructuredArrow.hom_ext _ _ (Subtype.ext e)
  have : (dropTail F x L c s).EssSurj := by
    constructor
    intro t
    have ht := (cons_iff ..).mp t.ok
    let a : Refinement F x (c :: L) :=
      ⟨_, t.map ≫ s.map, _, (tail_iff ..).mp ht.1⟩
    exact ⟨StructuredArrow.mk (Y := a) ⟨t.map, rfl, ht.2⟩, ⟨Iso.refl _⟩⟩
  exact {}

/-! ## Depth induction -/

private def All (n : ℕ) : Prop :=
  ∀ {P : Prism} (x : X.obj (op P)) (L : List (F.Label P)),
    valid F x L → NerveFillsBoundaries n (Refinement F x L)

private theorem joint_step {n : ℕ} (ih : All F n)
    (v : valid F x L) (j : joint F x L) :
    NerveFillsBoundaries (n+1) (Refinement F x L) := by
  obtain ⟨b, hb⟩ := j
  have vb := valid_cons F x L b v (hb.1.trans (X.map_id_apply _ x))
  refine (nerveFillsBoundaries_structured (drop F x L b) ?_).2
    ((cons_aspheric F x L b hb).nerveFillsBoundaries (n+1))
  intro s
  have := dropTail_equivalence F x L b s
  apply (nerveFillsBoundaries_iff_equiv _ (dropTail F x L b s).asEquivalence).mpr
  exact ih _ _ (valid_cons F _ _ _ (valid_restrict F _ _ _ vb) s.ok.1)

private theorem all_depth (h : F.Local) (n : ℕ) :
    All F n := by
  induction n with
  | zero =>
    intro P x L v
    have loc : (plotsOver F x L).Local := h _ x L v
    obtain ⟨b, hb⟩ := loc.const Prism.unit P.point
    exact NerveFillsBoundaries.zero ⟨_, _, b, hb⟩
  | succ n ih =>
    intro P x L v
    have loc : (plotsOver F x L).Local := h _ x L v
    refine (nerveFillsBoundaries_structured (forget F x L) ?_).1 (loc.aspheric.nerveFillsBoundaries
        (n+1))
    intro p
    have := forgetTail_equivalence F x L p
    apply (nerveFillsBoundaries_iff_equiv _ (forgetTail F x L p).asEquivalence).mpr
    obtain ⟨b, hb⟩ := p.ok
    exact joint_step F _ _ ih (valid_restrict F _ _ _ v)
      ⟨b, (tail_iff ..).mpr hb⟩

private theorem aspheric (h : F.Local) (v : valid F x L) :
    Aspheric (Refinement F x L) :=
  aspheric_iff_nerveFillsBoundaries.mpr (fun n => all_depth F h n x L v)

end Refinement

private def commaState (z : X.Elements) :
    StructuredArrow z F.proj ⥤ Refinement F (P := z.1.unop) z.2 [] where
  obj a :=
    ⟨a.right.dom, a.hom.hom.unop, a.right.label, a.hom.map_val.symm, by simp⟩
  map f := ⟨f.right.val, by
    have w := congrArg Functor.Elements.Hom.hom (StructuredArrow.w f)
    exact congrArg Quiver.Hom.unop w, f.right.prop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem uFinal_proj (h : F.Local) : HomotopyFinal F.proj := by
  intro z
  have : (commaState F z).Faithful := by
    constructor
    intro a b f g h
    have w := congrArg Subtype.val h
    exact StructuredArrow.hom_ext _ _ (Subtype.ext w)
  have : (commaState F z).Full := by
    constructor
    intro a b f
    exact ⟨StructuredArrow.homMk ⟨f.val, f.prop.2⟩
      (Functor.Elements.hom_ext (congrArg Quiver.Hom.op f.prop.1)), rfl⟩
  have : (commaState F z).EssSurj := by
    constructor
    intro s
    let a : F.Total := ⟨s.dom, s.label⟩
    let u : z ⟶ F.proj.obj a := ⟨s.map.op, s.ok.1.symm⟩
    exact ⟨StructuredArrow.mk u, ⟨Iso.refl _⟩⟩
  have : (commaState F z).IsEquivalence := {}
  apply (aspheric_iff_of_equivalence (commaState F z).asEquivalence).mpr
  exact Refinement.aspheric F _ _ h (by intro a ha; cases ha)

theorem matches_local (h : F.Local) :
    DiscreteHocolimEquiv (Y := X) base F.aug :=
  (F.matches_iff).mpr (F.uFinal_proj h).nerve_weakEq

end LabelSystem

theorem descent : Descent where
  flags := LabelSystem.matches_local
  coflags F h := F.dual_match_iff.mp (F.dual.matches_local h)
  subdivision := subdivision_resolves
  shrinking := shrinking_resolves

end

end OAI.Topology.PrismDescent
