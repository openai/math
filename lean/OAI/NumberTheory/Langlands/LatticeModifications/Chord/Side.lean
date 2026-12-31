module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Noise
public import OAI.NumberTheory.Langlands.DG.SwapDiag

/-!
# Chord transposition

To compare twice-evaluated diagrams after swapping, it suffices to see
that transposition identifies slice diagrams. Use quiver probes on the
other variable, e.g. restricting enhanced functors to some generators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open CategoryTheory DG

variable {K L : Shape} {D : DGCat.{0}}

def twist (K L : Shape) (D : DGCat) : Diag K (L ⤇ D) ⥤ Diag L (K ⤇ D) :=
  (swapDiag K L D).h

lemma twist_twist (K L : Shape) (D : DGCat) :
    twist K L D ⋙ twist L K D = 𝟭 _ := by
  rw [twist, twist, ← Strict.comp_h, swapDiag_swapDiag, Strict.id_h]

lemma twist_row (x : Diag K (L ⤇ D)) (i : K.Obj) :
    ((vert D i).post L).obj ((twist _ _ _).obj x) = x.ob i :=
  congrArg (fun f => f.obj x) (post_vert_swap ..)

lemma twist_lift (x : Diag L (K ⤇ D)) :
    ∃ y, (twist K L D).obj y = x :=
  ⟨_, congrArg (fun f => f.obj x) (twist_twist ..)⟩

lemma twist_double (x y : Diag K (L ⤇ D)) : Double (twist K L D) x y := by
  let e := CategoryTheory.Equivalence.mk (twist K L D) (twist L K D)
    (eqToIso (twist_twist _ _ _).symm) (eqToIso (twist_twist _ _ _))
  change Double e.functor x y
  exact ⟨e.functor.map_injective, e.functor.map_surjective⟩

/-- Choose vertices and arrows testing diagrams, naturally under strict
functors. -/
structure Scout (K : Shape) (G : Graph) where
  place : G.Obj → K.Obj
  shot {D : DGCat.{0}} (x : Diag K D) {a b} (e : G.edge a b) :
    x.ob (place a) ⟶ x.ob (place b)
  nat {D : DGCat.{0}} {x y : Diag K D} (f : x ⟶ y) {a b} (e : G.edge a b) :
    shot x e ≫ atV f (place b) = atV f (place a) ≫ shot y e
  post {C D : DGCat.{0}} (F : Strict C D) (x : Diag K C) {a b} (e : G.edge a b) :
    shot ((F.post K).obj x) e = F.h.map (shot x e)

namespace Scout

variable {G : Graph} (p : Scout K G)

def graph (G : Graph) : Scout G.shape G :=
  ⟨id, fun x _ _ e => x.sketch.map e,
    fun f _ _ e => atV_naturality f (G.arrow_gen e), fun F _ _ _ e => F.post_arm _ (G.arrow_gen e)⟩

def on {C : DGCat.{0}} (r : G.Rep C.Obj) : Scout C.bar G where
  place := r.obj
  shot x _ _ e := x.h.map (r.map e)
  nat f _ _ _ := atV_nat f _
  post F x _ _ e := by
    obtain ⟨f, h⟩ := C.π_surjective (r.map e)
    rw [← h, DGCat.Obj.h_map_arm, F.post_arm, x.h_map_arm]

def see (D : DGCat.{0}) : Diag K D ⥤ G.Rep D.Obj where
  obj x := ⟨fun a => x.ob (p.place a), p.shot x⟩
  map f := ⟨fun a => atV f (p.place a), fun e => p.nat f e⟩
  map_id _ := Graph.Rep.hom_ext fun _ => atV_id ..
  map_comp _ _ := Graph.Rep.hom_ext fun _ => atV_comp ..

abbrev east (D : DGCat.{0}) : Diag shape (K ⤇ D) ⥤ Ray (G.Rep D.Obj) :=
  hear _ ⋙ Ray.mapping (p.see D)

abbrev west (D : DGCat.{0}) : Diag shape (K ⤇ D) ⥤ Ray (G.Rep D.Obj) :=
  twist .. ⋙ p.see _ ⋙ hearGraph G D

private lemma shot_heq {x y : Diag K D} (h : x = y) {a b} (e : G.edge a b) :
    HEq (p.shot x e) (p.shot y e) := by cases h; rfl

private lemma step_heq {x y : Diag shape D} (h : x = y) (s : Seg) :
    HEq (step x s) (step y s) := by cases h; rfl

private lemma weft (x : Diag shape (K ⤇ D)) (t : shape.Obj) {a b} (e : G.edge a b) :
    p.shot (x.ob t) e = atV (p.shot ((twist _ _ _).obj x) e) t := by
  let y := (twist _ _ _).obj x
  have h : ((vert D t).post K).obj y = x.ob t :=
    congrArg (fun f => f.obj x) (post_vert_swap ..)
  exact (eq_of_heq (p.shot_heq h.symm e)).trans (p.post (vert D t) y e)

private lemma warp (x : Diag shape (K ⤇ D)) (s : Seg) (i : K.Obj) :
    atV (step x s) i = step (((twist _ _ _).obj x).ob i) s := by
  have h : ((twist _ _ _).obj x).ob i = ((vert D i).post shape).obj x :=
    congrArg (fun f => f.obj x) (vert_swap ..)
  exact ((vert D i).post_arm x (edge_arrow s)).symm.trans
    (eq_of_heq (step_heq h.symm s))

private lemma map_heq {C E : Type*} [Category* C] [Category* E]
    {F H : C ⥤ E} (h : F = H) {a b : C} (f : a ⟶ b) :
    HEq (F.map f) (H.map f) := by cases h; rfl

private lemma beam {x y : Diag shape (K ⤇ D)} (f : x ⟶ y)
    (t : shape.Obj) (i : K.Obj) :
    atV (atV f t) i = atV (atV ((twist _ _ _).map f) i) t := by
  have h : (vert _ t).h ⋙ (vert D i).h =
      twist shape K D ⋙ (vert _ i).h ⋙ (vert D t).h := by
    rw [twist, ← Strict.comp_h, ← Strict.comp_h, ← Strict.comp_h,
      Strict.comp_assoc, vert_swap, Strict.vert_post]
  exact eq_of_heq (map_heq h f)

private lemma closeId {C : Type*} [Category* C] {X Y : C} {f g : X ⟶ Y}
    (h : f = g) : f ≫ 𝟙 _ = 𝟙 _ ≫ g := by simp [h]

private def row (x : Diag shape (K ⤇ D)) :
    (p.east D).obj x ≅ (p.west D).obj x :=
  Ray.Link.iso {
    app := fun t => Graph.Rep.isoMk (fun _ => .refl _)
      (fun e => closeId (p.weft x t e))
    nat := fun s => Graph.Rep.hom_ext (fun a => closeId (warp x s (p.place a)))
  }

/-- Swapping DG variables does not change the induced ray of quiver
representations up to natural isomorphism. -/
lemma swapIso (D : DGCat.{0}) : Nonempty (p.east D ≅ p.west D) :=
  ⟨NatIso.ofComponents p.row (fun f => Ray.Arrow.ext fun t =>
    Graph.Rep.hom_ext fun a => closeId (beam f t (p.place a)))⟩

end Scout
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
