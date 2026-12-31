module

public import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Rat.Encodable
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Flight
public import OAI.NumberTheory.Langlands.Cube.Total
import OAI.NumberTheory.Langlands.Cube.Raise
import OAI.NumberTheory.Langlands.DG.ChangeCells

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

/-!
## Countable data control scripts
-/

@[expose] public section

open _root_.CategoryTheory DG Filter

variable {I : Type} (l : Filter I)

/-- Literal stabilization, up to the eventual equalities of objects. -/
structure Settles {C D : Type} [Category.{0} C] [Category.{0} D]
    (F : I → C ⥤ D) (G : C ⥤ D) : Prop where
  obj (x) : ∀ᶠ i in l, (F i).obj x = G.obj x
  map {x y} (f : x ⟶ y) : ∀ᶠ i in l, (F i).map f ≍ G.map f

structure SettlesDG {C D : DGCat.{0}} (F : I → Strict C D) (G : Strict C D) : Prop where
  obj (x) : ∀ᶠ i in l, (F i).obj x = G.obj x
  map {x y} (f : C.hom x y) : ∀ᶠ i in l, (F i).map f ≍ G.map f

variable {l}

namespace SettlesDG
variable {C D : DGCat.{0}} {F : I → Strict C D} {G : Strict C D}

private lemma heqπ {x y x' y' : C.Obj} {f : C.Z x y} {g : C.Z x' y'}
    (h : x = x') (k : y = y') (m : f.1 ≍ g.1) : C.π f ≍ C.π g := by
  subst x' y'
  cases Subtype.ext (a1 := f) (a2 := g) (eq_of_heq m)
  rfl

lemma h (s : SettlesDG l F G) : Settles l (fun i => (F i).h) G.h where
  obj := s.obj
  map {x y} f := by
    obtain ⟨f,rfl⟩ := C.π_surjective f
    filter_upwards [s.obj x, s.obj y, s.map f.1] with _ hx hy e
    rw [Strict.h_map_π, Strict.h_map_π]
    exact heqπ hx hy e

lemma post (s : SettlesDG l F G) [CountableInterFilter l] (K : Shape)
    [Countable K.Obj] [∀ x y, Countable (K.edge x y)] :
    SettlesDG l (fun i => (F i).post K) (G.post K) := by
  have obj (x : Diag K C) : ∀ᶠ i in l, ((F i).post K).obj x = (G.post K).obj x := by
    filter_upwards [(eventually_countable_forall.mpr fun a => s.obj (x.ob a)),
      (eventually_countable_forall.mpr fun a => eventually_countable_forall.mpr fun b =>
        eventually_countable_forall.mpr fun e : K.edge a b => s.map (x.on e))] with i hx hy
    refine Diag.ext (funext hx) (fun e => ?_)
    rw [Strict.post_on, Strict.post_on]
    exact hy _ _ _
  refine ⟨obj, ?_⟩
  intro x y f
  filter_upwards [obj x, obj y,
    (eventually_countable_forall.mpr fun a => eventually_countable_forall.mpr fun b =>
      eventually_countable_forall.mpr fun e : K.edge a b => s.map (Diag.eval f e))]
    with i hx hy k
  refine Diag.hom_heq hx hy (fun e => ?_)
  rw [Strict.eval_post, Strict.eval_post]
  exact k _ _ _

private lemma small_edge (Q : Graph) (x y : Q.Obj) [Finite (Q.edge x y)] :
    Countable (Q.shape.edge x y) := by
  let := Fintype.ofFinite (Q.edge x y)
  let := Fintype.ofFinite (PLift (x = y))
  let pt (i j) (e : i = j) : Q.Cell i j := e ▸ (Graph.Cell.pt i)
  have : Finite (Q.Cell x y) :=
    Finite.of_surjective
      (Sum.elim (fun h : PLift (x = y) => pt _ _ h.down) Graph.Cell.edge) (by
        intro c
        cases c with
        | pt => exact ⟨.inl ⟨rfl⟩, rfl⟩
        | edge e => exact ⟨.inr e, rfl⟩)
  change Countable (Π₀ _ : Q.Cell x y, ℚ)
  exact Function.Injective.countable (f := fun v => (v : Q.Cell x y → ℚ))
    (fun _ _ e => DFunLike.coe_injective e)

lemma script (s : SettlesDG l F G) [CountableInterFilter l] :
    Settles l (fun i => ((F i).post seq).h) (G.post seq).h := by
  have : Countable seq.Obj := inferInstanceAs (Countable ℕ)
  have size (x y) : Countable (seq.edge x y) := by
    have : Subsingleton (seqGraph.edge x y) := ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩
    exact small_edge seqGraph x y
  let := size
  exact (s.post seq).h

end SettlesDG

namespace Settles
variable {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive C]
  [Preadditive D] [Linear ℚ C] [Linear ℚ D]
  {F : I → C ⥤ D} {G : C ⥤ D} [∀ i, (F i).Additive] [G.Additive]

lemma cpx (s : Settles l F G) :
    SettlesDG l (fun i => cpx.map (F i)) (cpx.map G) where
  obj x := by
    filter_upwards [(eventually_all.mpr fun j => s.obj (x.cell j)),
      (eventually_all.mpr fun j => eventually_all.mpr fun k => s.map (x.d j k))]
      with i hc hm
    unfold cpx.map
    dsimp only
    erw [tw.Object.mk.injEq]
    refine ⟨?_, ?_⟩
    · congr; exact funext hc
    · apply Function.hfunext rfl
      intro j k h
      cases eq_of_heq h
      apply Function.hfunext rfl
      intro a b g
      cases eq_of_heq g
      exact hm _ _
  map {x y} f := by
    filter_upwards [(eventually_all.mpr fun j => eventually_all.mpr fun k =>
      s.map (show x.cell j ⟶ y.cell k from f j k))] with i hm
    apply Function.hfunext rfl
    intro j k h
    cases eq_of_heq h
    apply Function.hfunext rfl
    intro a b g
    cases eq_of_heq g
    exact hm _ _

end Settles

end

/-!
## Denominator transfer from small data
-/

@[expose] public section

open _root_.CategoryTheory DG Filter

variable {B R : Type} [Category.{0} B] [Category.{0} R] [Preadditive B]
  [Preadditive R] [Linear ℚ B] [Linear ℚ R] {D : DGCat.{0}}
  (j : Enh (cpx R) D)

/-- Entrywise denominator between two additive tasks on a site. -/
def Reboard (i y : B ⥤ R) : Prop :=
  ∃ α : i ⟶ y, ∀ b, IsIso (j.h.map ((cpx.ι R).map (α.app b)))

variable {j} [Stable D]

abbrev shuttleSeq (i : B ⥤ R) [i.Additive] := ((cpx.map i).post seq).h

omit [Stable D] in
lemma Over.iso_post {X Y : Diag seq (cpx R)} {f : X ⟶ Y} (h : Over j f) :
    Nonempty (j.comp X ≅ j.comp Y) := by
  have : IsIso ((j.post seq).h.map f) :=
    isIso_of_atV _ fun i => by rw [atV_post_enh]; exact h i
  exact ⟨asIso ((j.post seq).h.map f)⟩

namespace Reboard
variable {i y : B ⥤ R} [i.Additive] [y.Additive]
variable [MoritaLaw]

private lemma cell (α : i ⟶ y) (h : ∀ b, IsIso (j.h.map ((cpx.ι R).map (α.app b))))
    (X : (cpx B).Obj) :
    IsIso (j.h.map ((cpx.mapTrans α).h.app X)) := by
  let Y := (cpx.map y).obj X
  exact cpx.isIso_along ((cpx.map i).obj X) Y.cell Y.d Y.d_zero Y.d_sq
    (fun a => α.app (X.cell a)) (fun a b => (α.naturality (X.d a b)).symm)
    j (fun _ => h _)

lemma cpxOver (k : Reboard j i y) (X : (cpx B).Obj) :
    ∃ f : (cpx.map i).obj X ⟶ (cpx.map y).obj X, IsIso (j.h.map f) :=
  let ⟨α,h⟩ := k
  ⟨_, cell α h X⟩

-- Speed through defeqs of script postcomposition
set_option backward.isDefEq.lazyProjDelta false in
lemma seqOver (k : Reboard j i y) :
    ∃ β : shuttleSeq i ⟶ shuttleSeq y, ∀ X, Over j (β.app X) := by
  have e (i : B ⥤ R) [i.Additive] :
      shuttleSeq i = ((cpx.map i).enh.post seq).h := by
    rw [Strict.enh_post, Strict.enh_h]
  rw [e i, e y]
  obtain ⟨α,h⟩ := k
  let τ := (cpx.mapTrans α).enh
  refine ⟨⟨fun X => (X.pre _).h.map τ, fun _ _ f => interchange τ f⟩, ?_⟩
  intro X n
  change IsIso (j.h.map (atV ((X.pre _).h.map (cpx.mapTrans α).enh) n))
  rw [atV_pre, Strict.Trans.atV_enh]
  exact cell α h _

end Reboard

variable (j)

/-- A single-motion certificate. -/
def Booster (i : B ⥤ R) (p : R → Prop) : Prop :=
  ∃ (n : ℕ) (K : Cube.Vtx n ⥤ (B ⥤ R)),
    (∀ v, (K.obj v).Additive) ∧
    Reboard j i (K.obj ⊥) ∧
    (∀ b, Limits.IsZero (j.h.obj (Cube.tot (K ⋙ (evaluation B R).obj b)))) ∧
    ∀ v ≠ ⊥, ∀ b, p ((K.obj v).obj b)

/-- Complex-level raising: reach controlled cells after denominator. -/
def Raises (X : (cpx R).Obj) (p : R → Prop) : Prop :=
  ∃ Y, ∃ f : X ⟶ Y, IsIso (j.h.map f) ∧ Built p Y

variable {j}

lemma Booster.raises [MoritaLaw] {i : B ⥤ R} [i.Additive]
    {p : R → Prop} (boost : Booster j i p) (X : (cpx B).Obj) :
    Raises j ((cpx.map i).obj X) p := by
  obtain ⟨n,K,add,k,z,t⟩ := boost
  obtain ⟨f,hf⟩ := k.cpxOver X
  obtain ⟨Y,_,⟨g,_,s⟩,b,u⟩ :=
    Cube.raise X K (D.triCat.stable_zero.comap j.exact) (stable_built p)
      (fun _ => z _) (fun v hv => .cells (fun _ => t v hv _))
  have := (j.exact s).iso₁ u
  exact ⟨Y, f ≫ g, by rw [Functor.map_comp]; infer_instance, b⟩

lemma settles_raises [MoritaLaw] {I : Type} {l : Filter I} [l.NeBot]
    {i : I → B ⥤ R} [∀ t, (i t).Additive] {u : B ⥤ R} [u.Additive]
    (s : Settles l i u) {p : R → Prop} (h : ∀ t, Booster j (i t) p)
    (X : (cpx B).Obj) : Raises j ((cpx.map u).obj X) p := by
  obtain ⟨t,e⟩ := (s.cpx.obj X).exists
  rw [← e]
  exact (h t).raises X

variable {L : DGCat.{0}} (j₀ : Enh L D)
variable (j) (P : Price D.triCat) (p : ℝ)

/-- Final clause of a pre-bundling flight. -/
def Predicted (gold : Diag seq L → Prop) (W : Diag seq L) : Prop :=
  ∃ (K : Diag seq L) (k : K ⟶ W), gold K ∧ Predict P p ((j₀.post seq).h.map k)

abbrev Flies (accept gold : Diag seq L → Prop) {n : Type}
    {W : Diag seq L} {Y : n → Diag seq L} (f : ∀ a, W ⟶ Y a) : Prop :=
  ∃ (W' : Diag seq L) (g : W ⟶ W'), Over j₀ g ∧
    (∀ a, ∃ (y : Diag seq L) (s : Y a ⟶ y), Over j₀ s ∧ accept y ∧
      ∃ t, f a ≫ s = g ≫ t) ∧
    Predicted j₀ P p gold W'

/-- Functorial certificate, for predicting the displayed cut on a sweep
input with specified displayed isomorphism type, after translation. -/
def Glider (i : B ⥤ R) [i.Additive]
    (accept gold : Diag seq (cpx R) → Prop) (X : Diag seq D) : Prop :=
  ∃ (y : B ⥤ R) (_ : y.Additive), Reboard j i y ∧
    (∀ Z, accept ((shuttleSeq i).obj Z) → accept ((shuttleSeq y).obj Z)) ∧
    ∀ Z, Nonempty (X ≅ j.comp ((shuttleSeq y).obj Z)) →
      Predicted j P p gold ((shuttleSeq y).obj Z)

variable {j P p} {n : Type}

section
variable {j₀} {accept gold : Diag seq L → Prop}
  {W W' : Diag seq L} {Y Y' : n → Diag seq L}

lemma Flies.iso (f : ∀ a, W ⟶ Y a) (e : W ≅ W') (d : ∀ a, Y a ≅ Y' a)
    (k : Flies j₀ P p accept gold (fun a => e.inv ≫ f a ≫ (d a).hom)) :
    Flies j₀ P p accept gold f := by
  obtain ⟨_,g,hg,l,m⟩ := k
  refine ⟨_,_,(Over.iso e.hom).comp hg, ?_,m⟩
  intro a
  obtain ⟨_,s,hs,u,t,w⟩ := l a
  refine ⟨_,_,(Over.iso (d a).hom).comp hs,u,t,?_⟩
  rw [Category.assoc e.hom, ← w]
  simp

private lemma Flies.nudge
    (h : W = W') (k : Y = Y') (x : Diag seq D)
    (f : ∀ a, W ⟶ Y a) (g : ∀ a, W' ⟶ Y' a) (m : ∀ a, f a ≍ g a)
    (l : Nonempty (x ≅ j₀.comp W) → (∀ a, accept (Y a)) → Flies j₀ P p accept gold f) :
    Nonempty (x ≅ j₀.comp W') → (∀ a, accept (Y' a)) → Flies j₀ P p accept gold g := by
  subst W' Y'
  have : f = g := funext (fun _ => eq_of_heq (m _))
  subst g
  exact l

end

variable [MoritaLaw] {accept gold : Diag seq (cpx R) → Prop} {X : Diag seq D}

/-- Solve flight problem after specifying all site inputs. -/
def Glides (j : Enh (cpx R) D) (P : Price D.triCat) (p : ℝ)
    (i : B ⥤ R) [i.Additive] (accept gold : Diag seq (cpx R) → Prop) (X : Diag seq D) : Prop :=
  ∀ (n : Type) [Finite n] (W : Diag seq (cpx B)) (Y : n → Diag seq (cpx B))
    (f : ∀ a, W ⟶ Y a), Nonempty (X ≅ j.comp ((shuttleSeq i).obj W)) →
    (∀ a, accept ((shuttleSeq i).obj (Y a))) →
      Flies j P p accept gold (fun a => (shuttleSeq i).map (f a))

lemma Glider.glides {i : B ⥤ R} [i.Additive] (k : Glider j P p i accept gold X) :
    Glides j P p i accept gold X := by
  obtain ⟨y,ya,b,a,h⟩ := k
  obtain ⟨β,c⟩ := b.seqOver
  intro _ _ W Y f e g
  exact ⟨_,_,c W, fun m => ⟨_,_,c _,a _ (g m),_,β.naturality (f m)⟩,
    h W ⟨e.some ≪≫ (c W).iso_post.some⟩⟩

-- Speed through defeqs of script postcomposition
set_option backward.isDefEq.lazyProjDelta false in
lemma settles_glides {I : Type} {l : Filter I} [l.NeBot] [CountableInterFilter l]
    {i : I → B ⥤ R} [∀ t, (i t).Additive] {u : B ⥤ R} [u.Additive]
    (s : Settles l i u) (h : ∀ t, Glider j P p (i t) accept gold X) :
    Glides j P p u accept gold X := by
  intro n _ W Y f
  have z := s.cpx.script
  obtain ⟨t,e,d,g⟩ := ((z.obj W).and
    ((eventually_all.mpr fun a => z.obj (Y a)).and
      (eventually_all.mpr fun a => z.map (f a)))).exists
  exact Flies.nudge e (funext d) X _ _ g ((h t).glides n W Y f)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
