module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Square
import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Mono
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG


/-!
Reading the recipe directly as an iteration on stable categories.
-/

open SealCell

attribute [local instance] DG.hasColimits_shape

/-- A chain of stable categories with enhanced evaluation functors. -/
structure Stair (B : SealBase) where
  cat : Stages → DGCat.{0}
  [stable (i) : Stable (cat i)]
  eval (i) : Enh (cat i) B.T
  map {i j} : (i ⟶ j) → (stage (eval i) ⟶ stage (eval j))
  map_id (i) : map (𝟙 i) = 𝟙 _
  map_comp {i j k} (a : i ⟶ j) (b : j ⟶ k) : map (a ≫ b) = map a ≫ map b

attribute [instance] Stair.stable

variable {B : SealBase}

@[implicit_reducible] def Stair.diagram (s : Stair B) : Stages ⥤ Over B.T.bar where
  obj i := stage (s.eval i)
  map := s.map
  map_id := s.map_id
  map_comp := s.map_comp

/-- At the apex, stable hull of the colimit of presentations;
supplied with evaluation. -/
def Lands {J : Type} [SmallCategory J] {T : Shape} (F : J ⥤ Over T)
    {X : Over T} (a : ∀ i, F.obj i ⟶ X) : Prop :=
  ∃ (c : Cocone F) (u : c.pt ⟶ X),
    Nonempty (IsColimit ((Over.forget T).mapCocone c)) ∧ Free u.left ∧
    ∀ i, c.ι.app i ≫ u = a i

/-- One step: enhanced pushout attaching cells, with prescribed evaluations.
The transition and attaching functor are those in the square. -/
def Ascends (B : SealBase) (m : Seal.Mode)
    {C D : DGCat.{0}} (x : Enh C B.T) (y : Enh D B.T)
    (f : stage x ⟶ stage y) : Prop :=
  let s := site B m
  f.left.Mono ∧
    ∃ g, ViaSquare (C := C) (D := D) (s.tub (key x)) (s.wall (key x)) g f.left ∧
      g ≫ key y = Sigma.desc (fun r : s.Request (key x) => r.c)

/-- Literal recipe on **stable** categories. -/
structure Parade (B : SealBase) (m : Seal.Mode) {S : DGCat.{0}} [Stable S]
    (x : Diag B.K S) (p : Enh S B.T) where
  stair : Stair B
  start : stage B.eval ⟶ stage (stair.eval ⊥)
  free : Free start.left
  next (i) : Ascends B m _ _ (stair.map (homOfLE (Order.le_succ i)))
  limit (j) (hj : Order.IsSuccLimit j) :
    Lands ((Set.principalSegIio j).monotone.functor ⋙ stair.diagram)
      (fun i => stair.map (homOfLE (show i.val < j from i.property).le))
  endMap (i) : stage (stair.eval i) ⟶ stage p
  lands : Lands stair.diagram endMap
  gen : (start ≫ endMap ⊥).left = key x

open Category

set_option backward.isDefEq.respectTransparency false in
private theorem landsAux {T : Shape} {J : Type} [LinearOrder J]
    {F : J ⥤ Over T} (c : Cocone F) (hc : IsColimit c) (G : J ⥤ Over T)
    (s : J → J) (lt : ∀ i, i < s i) (step : ∀ {i j}, i < j → s i ≤ j)
    (u : ∀ i, F.obj i ⟶ G.obj i)
    (v : ∀ i, G.obj i ⟶ F.obj (s i))
    (fac : ∀ i, u i ≫ v i = F.map (homOfLE (lt i).le))
    (move : ∀ i j (h : i < j),
      G.map (homOfLE h.le) = v i ≫ F.map (homOfLE (step h)) ≫ u j)
    {X} (f : c.pt ⟶ X) (hf : Free f.left) :
    Lands G (fun i => v i ≫ c.ι.app (s i) ≫ f) := by
  have nat (i j) (g : i ⟶ j) : F.map g ≫ u j = u i ≫ G.map g := by
    rcases (leOfHom g).eq_or_lt with rfl|h
    · rw [Subsingleton.elim g (𝟙 _),F.map_id,G.map_id,id_comp,comp_id]
    · rw [Subsingleton.elim g (homOfLE h.le),move i j h,← assoc,fac,← assoc,← F.map_comp]
      congr 2
  let a i := v i ≫ c.ι.app (s i)
  have pre (i) : u i ≫ a i = c.ι.app i := by dsimp only [a]; rw [← assoc,fac,c.w]
  let d : Cocone G := {
    pt := c.pt
    ι := {
      app := a
      naturality := fun i j g => by
        change G.map g ≫ a j = a i ≫ 𝟙 _
        rw [comp_id]
        rcases (leOfHom g).eq_or_lt with rfl|h
        · rw [Subsingleton.elim g (𝟙 _),G.map_id,id_comp]
        · rw [Subsingleton.elim g (homOfLE h.le),move i j h,assoc,assoc,pre,c.w] }
  }
  let t : F ⟶ G := ⟨u,nat⟩
  let sub (e : Cocone G) : Cocone F := ⟨_,t ≫ e.ι⟩
  have succ (i) : v i ≫ u (s i) = G.map (homOfLE (lt i).le) := by
    rw [move _ _ (lt i)]
    change _ = _ ≫ F.map (𝟙 _) ≫ _
    rw [F.map_id,id_comp]
  let hd : IsColimit d := {
    desc := fun e => hc.desc (sub e)
    fac := fun e i => by
      change (v i ≫ _) ≫ _ = _
      rw [assoc,hc.fac]
      change v i ≫ u (s i) ≫ _ = _
      rw [← assoc,succ,e.w]
    uniq := fun e m h => hc.uniq (sub e) m (fun i => by
      rw [← pre,assoc]
      exact congrArg (u i ≫ ·) (h i))
  }
  exact ⟨d,f,⟨isColimitOfPreserves _ hd⟩,hf,fun _ => assoc ..⟩

namespace ParadeProof

open Order

variable {m : Seal.Mode} {S : DGCat.{0}} [Stable S] {x : Diag B.K S} {p : Enh S B.T}
  (r : Recipe B m x p)

private def v (i) : stage (r.next i).eval ⟶ r.F.obj (succ i) :=
  (site B m).toAttach _ ≫ (r.next i).iso.hom

private theorem uv (i) : (r.next i).unit ≫ v r i = r.F.map (homOfLE (le_succ i)) :=
  (assoc ..).symm.trans (r.next i).step

private def walk {i j} (g : i ⟶ j) : stage (r.next i).eval ⟶ stage (r.next j).eval :=
  if h : i < j then
    v r i ≫ r.F.map (homOfLE (succ_le_of_lt h)) ≫ (r.next j).unit
  else eqToHom (by obtain rfl := (leOfHom g).eq_or_lt.resolve_right h; rfl)

private theorem walk_id (i) : walk r (𝟙 i) = 𝟙 _ := dite_eq_right (lt_irrefl _)

private theorem walk_comp {i j k} (a : i ⟶ j) (b : j ⟶ k) :
    walk r (a ≫ b) = walk r a ≫ walk r b := by
  rcases (leOfHom a).eq_or_lt with rfl|h
  · rw [Subsingleton.elim a (𝟙 _),id_comp,walk_id,id_comp]
  rcases (leOfHom b).eq_or_lt with rfl|h'
  · rw [Subsingleton.elim b (𝟙 _),comp_id,walk_id,comp_id]
  rw [walk,dite_eq_left (h.trans h'),walk,dite_eq_left h,walk,dite_eq_left h',assoc,assoc,← assoc (r.next j).unit,
    uv,← assoc (r.F.map _),← r.F.map_comp,← assoc (r.F.map _),← r.F.map_comp]
  rfl

private abbrev stair : Stair B where
  cat i := (r.next i).cat
  eval i := (r.next i).eval
  map := walk r
  map_id := walk_id r
  map_comp := walk_comp r

private theorem lands : Lands (stair r).diagram
    (fun i => v r i ≫ r.final.ι.app (succ i) ≫ r.unit) :=
  landsAux _ r.colim (stair r).diagram succ lt_succ (fun h => succ_le_of_lt h)
    (fun i => (r.next i).unit) (v r) (uv r) (fun _ _ h => dite_eq_left h) r.unit r.free

private theorem limit (j) (hj : IsSuccLimit j) :
    Lands ((Set.principalSegIio j).monotone.functor ⋙ (stair r).diagram)
      (fun i => (stair r).map (homOfLE (show i.val < j from i.property).le)) := by
  let s (i : Set.Iio j) : Set.Iio j := ⟨succ i.val,hj.succ_lt i.property⟩
  refine (congrArg (Lands _) (funext (fun i => ?_))).mp (landsAux _
    (r.F.isColimitOfIsWellOrderContinuous j hj) (((Set.principalSegIio j).monotone.functor ⋙
      (stair r).diagram)) s (fun i => lt_succ i.val)
    (fun {i l} h => succ_le_of_lt (show i.val < l.val from h))
    (fun i => (r.next i.val).unit) (fun i => v r i.val) (fun i => uv r i.val)
    (fun i l h => dite_eq_left (show i.val < l.val from h)) (r.next j).unit (r.next j).free)
  symm; exact dite_eq_left (show i.val < j from i.property)

private theorem ascends {C D : DGCat.{0}} [Stable C] [Stable D]
    (a : Enh C B.T) (b : Enh D B.T)
    (f : (site B m).attach (stage a) ⟶ stage b) (h : Free f.left) :
    Ascends B m a b ((site B m).toAttach _ ≫ f) := by
  refine ⟨comp_mono (mono_attach (site B m) Tile.mono _) h.1, _,
    viaSquare (site_tub _ _ _) (IsPushout.of_hasPushout _ _).flip h,?_⟩
  change (_ ≫ f.left) ≫ (stage b).hom = _
  erw [assoc,Over.w]
  exact pushout.inr_desc ..

private theorem nextStep (i) :
    Ascends B m _ _ (walk r (homOfLE (le_succ i))) := by
  rw [walk,dite_eq_left (lt_succ i)]
  unfold v
  change Ascends _ _ _ _ ((_ ≫ _) ≫ r.F.map (𝟙 _) ≫ _)
  rw [r.F.map_id,id_comp,assoc]
  exact ascends _ _ _ ((Free.ofIso ((Over.forget _).mapIso (r.next i).iso)).comp
    (r.next (succ i)).free)

end ParadeProof

open ParadeProof Order

set_option backward.isDefEq.respectTransparency false in
theorem Recipe.parade {m : Seal.Mode} {S : DGCat.{0}} [Stable S]
    {x : Diag B.K S} {p : Enh S B.T} (r : Recipe B m x p) :
    Nonempty (Parade B m x p) :=
  ⟨{ stair := stair r
     start := r.start.hom ≫ (r.next ⊥).unit
     free := (Free.ofIso ((Over.forget _).mapIso r.start)).comp (r.next ⊥).free
     next := nextStep r
     limit := ParadeProof.limit r
     endMap i := v r i ≫ r.final.ι.app (succ i) ≫ r.unit
     lands := lands r
     gen := by rw [assoc,← assoc (r.next ⊥).unit,uv,r.final.w_assoc]; exact r.gen }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
