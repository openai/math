module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Roll
public import OAI.NumberTheory.Langlands.DG.Glimmer

/-! # Reading a roll as a quiver diagram -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG CategoryTheory Filter

structure CellAt (G : Graph) {T : Type} (p : G.Obj → T → Prop) where
  seed : G.Obj
  pos : T
  live : p seed pos

variable {G : Graph} {T : Type} [Category.{0} T]
  {A B : Type*} [Category* A] [Category* B]

inductive ExposureEdge (G : Graph) {p : G.Obj → T → Prop} :
    CellAt G p → CellAt G p → Type
  | map {v t u h k} (f : t ⟶ u) : ExposureEdge G ⟨v,t,h⟩ ⟨v,u,k⟩
  | stroke {v w t h k} (e : G.edge v w) : ExposureEdge G ⟨v,t,h⟩ ⟨w,t,k⟩

abbrev StripQuiver (G : Graph) (p : G.Obj → T → Prop) : Graph where
  Obj := CellAt G p
  edge := ExposureEdge G

namespace Roll

/-- Strip a roll on *any* subset. -/
def strip (R : Roll G T A) (p : G.Obj → T → Prop) :
    (StripQuiver G p).Rep A where
  obj x := R.obj x.seed x.pos
  map
    | .map f => R.map _ f
    | .stroke e => R.stroke e _

-- Note: strip need not definitionally commute with post due to pattern matching.
def stripPost (R : Roll G T A) (F : A ⥤ B) (p) :
    (R.strip p).post F ≅ (R.post F).strip p :=
  Graph.Rep.isoMk (fun _ => .refl _) (by
    intro _ _ e
    cases e <;> exact (Category.comp_id _).trans (Category.id_comp _).symm)

def full (g : G.Rep (T ⥤ A)) : Roll G T A where
  live _ _ := True
  obj v t := (g.obj v).obj t
  map v := (g.obj v).map
  stroke e := (g.map e).app

def fullIso {x y : G.Rep (T ⥤ A)} (i : x ≅ y) (p) :
    (full x).strip p ≅ (full y).strip p :=
  Graph.Rep.isoMk
    (fun c => (Graph.Rep.isoAt i c.seed).app c.pos)
    (by
      intro _ _ e
      cases e with
      | map f => exact (i.hom.app _).naturality f
      | stroke e => exact NatTrans.congr_app (i.hom.naturality e) _)

def frame {R : Roll G T A} {x : G.Rep (T ⥤ A)}
    (i : (full x).strip R.live ≅ R.strip R.live) : R.Frame x where
  vertex v := {
    iso := fun t h => Graph.Rep.isoAt i ⟨v,t,h⟩
    naturality := fun f a b => i.hom.naturality (.map (h := a) (k := b) f) }
  naturality e _ a b := i.hom.naturality (.stroke (h := a) (k := b) e)

variable {I : Type*} {l : Filter I} {C : I → Type*} [∀ i, Category* (C i)]
  [∀ i, Limits.HasZeroMorphisms (C i)]

theorem glimmers {R : ∀ i, Roll G T (C i)} {x : ∀ i, G.Rep (T ⥤ C i)}
    (h : ∀ᶠ i in l, Nonempty ((R i).Frame (x i))) {p}
    (k : ∀ v t, p v t → ∀ᶠ i in l, (R i).live v t) :
    Glimmers l (fun i => (full (x i)).strip p) (fun i => (R i).strip p) := by
  refine Glimmers.of_partial
    (fun i c => Nonempty ((R i).Frame (x i)) ∧ (R i).live c.seed c.pos)
    (fun c => h.and (k _ _ c.live))
    (fun _ _ a => (a.1.some.vertex _).iso _ a.2)
    ?_
  intro v w e
  refine Filter.Eventually.of_forall (fun i a b => ?_)
  cases e with
  | map f => exact (a.1.some.vertex _).naturality f a.2 b.2
  | stroke e => exact a.1.some.naturality e _ a.2 b.2

end Roll
end OAI.NumberTheory.Langlands.LatticeModifications
