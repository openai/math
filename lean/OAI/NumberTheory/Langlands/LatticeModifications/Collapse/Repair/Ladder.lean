module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.DefectMesh
public import OAI.NumberTheory.Langlands.Probe.SubLine.Patch
import OAI.NumberTheory.Langlands.DG.Pointwise
import OAI.NumberTheory.Langlands.DG.Component

/-!
# Categorical staircase comparison

Given an approximate resolution and staircase data, construct the short
ladder of true resolutions, with explicit comparison to the approximate one
on three boxes.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Repair

open _root_.CategoryTheory DG Probe

set_option backward.isDefEq.lazyProjDelta false
section Transport

variable {C D L M R : Type*} [Category* C] [Category* D]
  [Category* L] [Category* M] [Category* R]

private lemma choose_iso (E : C ⥤ D) (U : D ⥤ L) [(E ⋙ U).IsEquivalence] (X : L) :
    ∃ (G : C) (f : U.obj (E.obj G) ⟶ X), IsIso f :=
  ⟨_, ((E ⋙ U).objObjPreimageIso X).hom, inferInstanceAs (IsIso (Iso.hom _))⟩

private lemma descend (E : C ⥤ D) (U : D ⥤ L) [(E ⋙ U).IsEquivalence]
    {A B : C} {Z} (a : U.obj (E.obj A) ⟶ Z) (b : U.obj (E.obj B) ⟶ Z) [IsIso b] :
    ∃ f : A ⟶ B, U.map (E.map f) ≫ b = a := by
  obtain ⟨f, hf⟩ := (E ⋙ U).map_surjective (X := A) (Y := B) (show _ ⟶ U.obj _ from a ≫ inv b)
  change U.map (E.map f) = a ≫ inv b at hf
  exact ⟨f, by rw [hf, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

private lemma transport (E : C ⥤ D) (U : D ⥤ L) (V : D ⥤ M) (W : D ⥤ R)
    [(E ⋙ U).IsEquivalence] [(E ⋙ V).IsEquivalence] [(E ⋙ W).IsEquivalence]
    (lan : ∀ X Y, Function.Bijective (U.map (X := E.obj X) (Y := Y)))
    {H H' : C} {F X Y : D} (h : H ⟶ H')
    (u : E.obj H ⟶ X) (u' : E.obj H' ⟶ Y) (v : F ⟶ X) (e : X ⟶ Y)
    (square : u ≫ e = E.map h ≫ u')
    (hu : IsIso (U.map u)) (hv : IsIso (V.map v))
    (hu' : IsIso (V.map u')) (he : IsIso (W.map (v ≫ e))) :
    ∃ (G B J : C) (i : G ⟶ H) (j : H ⟶ B) (k : B ⟶ H') (l : H' ⟶ J)
      (g : E.obj G ⟶ F)
      (b : V.obj (E.obj B) ⟶ V.obj F) (a : W.obj (E.obj J) ⟶ W.obj F),
      j ≫ k = h ∧ IsIso (U.map g) ∧ IsIso b ∧ IsIso a ∧
      V.map (E.map (i ≫ j)) ≫ b = V.map g ∧
      W.map (E.map (i ≫ j ≫ k ≫ l)) ≫ a = W.map g := by
  obtain ⟨G, d, hd⟩ := choose_iso E U (U.obj F)
  obtain ⟨g, rfl⟩ := (lan G F).2 d
  obtain ⟨i, hi⟩ := descend E U (U.map (g ≫ v)) (U.map u)
  have ie : E.map i ≫ u = g ≫ v := (lan G X).1 (by rw [Functor.map_comp, hi])
  obtain ⟨B, b, hb⟩ := choose_iso E V (V.obj F)
  obtain ⟨J, a, ha⟩ := choose_iso E W (W.obj F)
  obtain ⟨j, hj⟩ := descend E V (V.map u) (b ≫ V.map v)
  obtain ⟨k, hk⟩ := descend E V ((b ≫ V.map v) ≫ V.map e) (V.map u')
  obtain ⟨l, hl⟩ := descend E W (W.map u') (a ≫ W.map (v ≫ e))
  have fac : j ≫ k = h := by
    apply (E ⋙ V).map_injective
    change V.map (E.map (j ≫ k)) = V.map (E.map h)
    rw [← cancel_mono (V.map u'), E.map_comp, V.map_comp, Category.assoc, hk,
        ← Category.assoc, hj, ← V.map_comp, square, V.map_comp]
  refine ⟨G, B, J, i, j, k, l, g, b, a, fac, hd, hb, ha, ?_, ?_⟩
  · rw [← cancel_mono (V.map v), Category.assoc, E.map_comp, V.map_comp, Category.assoc,
      hj, ← V.map_comp, ie, V.map_comp]
  · rw [← Category.assoc j, fac, ← Category.assoc,
      ← cancel_mono (W.map (v ≫ e)), Category.assoc, E.map_comp, W.map_comp, Category.assoc,
      hl, ← W.map_comp, E.map_comp, Category.assoc, ← square, ← Category.assoc, ie,
      Category.assoc, W.map_comp]

-- Variant factoring the ambient reader; keep its action explicit for performance.
private lemma via {C' : Type*} [Category* C'] (E : C ⥤ C') (T : C' ⥤ D)
    (U : D ⥤ L) (V : D ⥤ M) (W : D ⥤ R)
    [((E ⋙ T) ⋙ U).IsEquivalence] [((E ⋙ T) ⋙ V).IsEquivalence]
    [((E ⋙ T) ⋙ W).IsEquivalence]
    (lan : ∀ X Y, Function.Bijective (U.map (X := (E ⋙ T).obj X) (Y := Y)))
    {H H' : C} {F X Y : C'} (h : H ⟶ H')
    (u : E.obj H ⟶ X) (u' : E.obj H' ⟶ Y) (v : F ⟶ X) (e : X ⟶ Y)
    (square : u ≫ e = E.map h ≫ u')
    (hu : IsIso (U.map (T.map u))) (hv : IsIso (V.map (T.map v)))
    (hu' : IsIso (V.map (T.map u'))) (he : IsIso (W.map (T.map (v ≫ e)))) :
    ∃ (G B J : C) (i : G ⟶ H) (j : H ⟶ B) (k : B ⟶ H') (l : H' ⟶ J)
      (g : T.obj (E.obj G) ⟶ T.obj F)
      (b : V.obj (T.obj (E.obj B)) ⟶ V.obj (T.obj F))
      (a : W.obj (T.obj (E.obj J)) ⟶ W.obj (T.obj F)),
      j ≫ k = h ∧ IsIso (U.map g) ∧ IsIso b ∧ IsIso a ∧
      V.map (T.map (E.map (i ≫ j))) ≫ b = V.map g ∧
      W.map (T.map (E.map (i ≫ j ≫ k ≫ l))) ≫ a = W.map g := by
  rw [T.map_comp] at he
  have t : T.map u ≫ T.map e = T.map (E.map h) ≫ T.map u' := by
    rw [← T.map_comp, square, T.map_comp]
  exact transport (E ⋙ T) U V W lan h (T.map u) (T.map u') (T.map v) (T.map e)
    t hu hv hu' he

end Transport

variable {d : Unit → ℕ} {L m R : Unit → ℤ} {A : DGCat.{0}}
variable {H H' : Diag (shape ℤ d) A} {h : H ⟶ H'} {F : Raw d A}

@[expose] public section

/-- Restrict raw diagrams to complexes on the segment. -/
abbrev frame (d : Unit → ℕ) (L : Unit → ℤ) (A : DGCat.{0}) :
    Raw d A ⥤ Enh (cpx (SubLine d (Set.Ici L))) A :=
  ((cpx.map (SubLine.inc d _)).bar.pull A).h

/-- Restrict further to cells. -/
abbrev cells (d : Unit → ℕ) (L : Unit → ℤ) (A : DGCat.{0}) :
    Enh (cpx (SubLine d (Set.Ici L))) A ⥤ Diag (SubLine.shape d (Set.Ici L)) A :=
  ((tw.ι _).bar.pull A).h

abbrev window (d : Unit → ℕ) (L : Unit → ℤ) (A : DGCat.{0}) :=
  frame d L A ⋙ cells d L A

/-- Comparison on the window. -/
abbrev Trace (L : Unit → ℤ) (G : Diag (shape ℤ d) A) (F : Raw d A) :=
  (window d L A).obj ((raw d A).obj G) ⟶ (window d L A).obj F

def cornerMap {G} (g : Trace L G F) (x) (hx : L ≤ x) :
    G.ob (corner d x) ⟶ F.ob (corner d x) :=
  atV g (SubLine.mk d x hx)

lemma base_le {x} (hx : x ∈ box d m) : m ≤ x := fun i => (hx i).1

def LeftIso {G} (g : Trace L G F) : Prop :=
  ∀ x (hx : x ∈ box d L), IsIso (cornerMap g x (base_le hx))

/-- Trace agrees, up to target iso in the box, with the map of probes. -/
def Tracks {G B} (g : Trace L G F) (hm : L ≤ m) (f : G ⟶ B) : Prop :=
  ∀ x (hx : x ∈ box d m), ∃ b : B.ob (corner d x) ⟶ F.ob (corner d x), IsIso b ∧
    atV f (corner d x) ≫ b = cornerMap g x (hm.trans (base_le hx))

end

private lemma reader_eq (d : Unit → ℕ) (L : Unit → ℤ) (A : DGCat.{0}) :
    raw d A ⋙ window d L A = (SubLine.restrict d (Set.Ici L) A).h := by
  unfold raw window frame cells
  rw [← Strict.comp_h, ← Shape.Hom.comp_pull, ← Strict.comp_bar,
      ← Strict.comp_h, ← Shape.Hom.comp_pull]
  rfl

private abbrev trim (d : Unit → ℕ) (hm : L ≤ m) (A : DGCat.{0}) :=
  (SubLine.trim d (show box d m ⊆ Set.Ici L from fun _ hx => hm.trans (base_le hx)) A).h

private lemma at_both {K L M : Shape} (a : L.Hom K) (b : M.Hom L)
    {X Y : Diag K A} (f : X ⟶ Y) (i) :
    atV (((a.pull A).h ⋙ (b.pull A).h).map f) i = atV f (a.obj (b.obj i)) :=
  (atV_pull b _ _).trans (atV_pull a f _)

private lemma at_window {X Y : Raw d A} (f : X ⟶ Y) (L) (i : SubLine d (Set.Ici L)) :
    atV ((window d L A).map f) i = atV f (corner d i.level) :=
  at_both (cpx.map (SubLine.inc d (Set.Ici L))).bar (tw.ι _).bar f i

private lemma at_trim {X Y : Diag (SubLine.shape d (Set.Ici L)) A}
    (hm : L ≤ m) (f : X ⟶ Y) (x) (hx : x ∈ box d m) :
    atV ((trim d hm A).map f) (SubLine.mk d x hx) =
      atV f (SubLine.mk d x (hm.trans (base_le hx))) :=
  atV_pull _ _ _

private lemma iso_transport {C : Type*} [Category* C] {X Y : C} {f g : X ⟶ Y}
    (e : f = g) : IsIso g → IsIso f := by rw [e]; exact id

private lemma iso_at {K : Shape} {X Y : Diag K A} {f : X ⟶ Y}
    (h : IsIso f) (i) : IsIso (atV f i) := inferInstance

private lemma trim_iso (hm : L ≤ m) {X Y : Raw d A} (f : X ⟶ Y)
    (hf : ∀ x ∈ box d m, IsIso (atV f (corner d x))) :
    IsIso ((trim d hm A).map ((window d L A).map f)) := by
  refine isIso_of_atV _ fun i => ?_
  change SubLine d (box d m) at i
  exact iso_transport ((at_trim hm _ i.level i.2).trans (at_window f _ _)) (hf _ i.2)

private lemma leftIso {G} (g : Trace L G F)
    (hg : IsIso ((trim d (le_refl L) A).map g)) : LeftIso g := by
  intro x hx
  exact iso_transport (at_trim (le_refl L) g x hx).symm (iso_at hg _)

private lemma track_aux {K : Shape} {X Y Z : Diag K A} {f : X ⟶ Y} {g : X ⟶ Z}
    {b : Y ⟶ Z} (hb : IsIso b) (ef : f ≫ b = g) (i) {p q}
    (hf : atV f i = p) (hg : atV g i = q) : ∃ b, IsIso b ∧ p ≫ b = q := by
  subst p q
  exact ⟨_, iso_at hb i, by rw [← atV_comp, ef]⟩

private lemma tracks {G B} (g : Trace L G F) (hm : L ≤ m) (f : G ⟶ B)
    {b} (hb : IsIso b)
    (sq : (trim d hm A).map ((window d L A).map ((raw d A).map f)) ≫ b =
      (trim d hm A).map g) :
    Tracks g hm f := by
  intro x hx
  have rawEq : atV ((raw d A).map f) (corner d x) = atV f (corner d x) :=
    atV_pull _ _ _
  exact track_aux hb sq (SubLine.mk d x hx)
    (((at_trim hm _ x hx).trans (at_window _ _ _)).trans rawEq) (at_trim hm g x hx)

variable [SubLine.BoxAPI.{0}] [Stable A]

private local instance trimmed_eqv (hm : L ≤ m) :
    ((raw d A ⋙ window d L A) ⋙ trim d hm A).IsEquivalence := by
  rw [reader_eq, ← Strict.comp_h]
  rw [SubLine.trim_restrict]
  exact SubLine.BoxAPI.equivalence ..

private lemma trace_lan (L) (G : Diag (shape ℤ d) A) (X) :
    Function.Bijective ((trim d (le_refl L) A).map
      (X := (raw d A ⋙ window d L A).obj G) (Y := X)) := by
  rw [reader_eq]
  exact SubLine.BoxAPI.lan L Set.Subset.rfl _ Set.Subset.rfl G X

public lemma ladder (lm : L ≤ m) (lr : L ≤ R) (hh : Stairs L m R h F) :
    ∃ (G B J : Diag (shape ℤ d) A) (i : G ⟶ H) (j : H ⟶ B) (k : B ⟶ H')
      (l : H' ⟶ J) (g : Trace L G F), j ≫ k = h ∧ LeftIso g ∧ Tracks g lm (i ≫ j) ∧
        Tracks g lr (i ≫ j ≫ k ≫ l) := by
  obtain ⟨D, D', u, u', v, e, sq, hu, hv, hu', he⟩ := hh
  obtain ⟨G, B, J, i, j, k, l, g, b, a, fac, d', b', a', bs, asq⟩ :=
    via (raw d A) (window d L A) (trim d (le_refl L) A) (trim d lm A) (trim d lr A)
      (trace_lan L) h u u' v e sq (trim_iso (le_refl L) u hu) (trim_iso lm v hv)
      (trim_iso lm u' hu') (trim_iso lr (v ≫ e) he)
  exact ⟨G, B, J, i, j, k, l, g, fac, leftIso g d', tracks g lm _ b' bs, tracks g lr _ a' asq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Repair
