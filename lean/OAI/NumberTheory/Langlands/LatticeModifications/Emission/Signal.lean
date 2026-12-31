module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Roll

/-!
# Mapping generators with denominators

A signal from G to H assigns vertices and prescribes fraction constraints
on each edge. `Carry`: two reps match, including the fraction laws.
`Yoke`: the same for rolls, matching packets on common live domains.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open CategoryTheory DG

structure Signal (G H : Graph) where
  v : G.Obj → H.Obj
  paths {x y} : G.edge x y → Type
  den {x y} (e : G.edge x y) : paths e → Option (H.edge (v x) (v x))
  num {x y} (e : G.edge x y) : paths e → H.edge (v x) (v y)

namespace Signal
variable {G H : Graph} {C D T : Type*}
  [Category* C] [Category* D] [Category* T]
  (S : Signal G H)

def Full : Prop := ∀ {x y} (e : G.edge x y), Nonempty (S.paths e)

section
variable (X : G.Rep C) (Y : H.Rep C)

/-- Denominator arrow in a rep. -/
def peg {x y} (e : G.edge x y) (p : S.paths e) : Y.obj (S.v x) ⟶ Y.obj (S.v x) :=
  (S.den e p).elim (𝟙 _) Y.map

/-- Match on generators. -/
structure Carry where
  iso (x) : X.obj x ≅ Y.obj (S.v x)
  isIso {x y} (e : G.edge x y) (p : S.paths e) : IsIso (S.peg Y e p)
  commute {x y} (e : G.edge x y) (p : S.paths e) :
    S.peg Y e p ≫ (iso x).inv ≫ X.map e ≫ (iso y).hom = Y.map (S.num e p)

theorem peg_post (F : C ⥤ D) {x y} (e : G.edge x y) (p : S.paths e) :
    S.peg (Y.post F) e p = F.map (S.peg Y e p) := by
  unfold peg
  cases S.den e p
  · exact (F.map_id _).symm
  · rfl

end

section
variable (X : Roll G T C) (Y : Roll H T C)

def pin {x y} (e : G.edge x y) (p : S.paths e) (t : T) :
    Y.obj (S.v x) t ⟶ Y.obj (S.v x) t :=
  (S.den e p).elim (𝟙 _) (fun d => Y.stroke d t)

/-- Match over common live domains. -/
structure Yoke where
  iso (x t) : X.live x t → Y.live (S.v x) t → (X.obj x t ≅ Y.obj (S.v x) t)
  natural (x) {t u} (f : t ⟶ u) (a b c d) :
    X.map x f ≫ (iso x u c d).hom = (iso x t a b).hom ≫ Y.map (S.v x) f
  -- Both ends live! Important for estimates.
  isIso {x y} (e : G.edge x y) (p : S.paths e) (t) :
    X.live x t → Y.live (S.v x) t → X.live y t → Y.live (S.v y) t →
      IsIso (S.pin Y e p t)
  commute {x y} (e : G.edge x y) (p : S.paths e) (t a b c d) :
    S.pin Y e p t ≫ (iso x t a b).inv ≫ X.stroke e t ≫ (iso y t c d).hom =
    Y.stroke (S.num e p) t

theorem pin_post (F : C ⥤ D) {x y} (e : G.edge x y) (p : S.paths e) (t) :
    S.pin (Y.post F) e p t = F.map (S.pin Y e p t) := by
  unfold pin
  cases S.den e p
  · exact (F.map_id _).symm
  · rfl

end

variable {S}

def Yoke.post {X : Roll G T C} {Y : Roll H T C} (y : S.Yoke X Y) (F : C ⥤ D) :
    S.Yoke (X.post F) (Y.post F) where
  iso x t a b := F.mapIso (y.iso x t a b)
  natural x _ _ f a b c d := by
    simpa only [Functor.map_comp] using! congrArg F.map (y.natural x f a b c d)
  isIso e p t a b c d := by
    have := y.isIso e p t a b c d
    rw [pin_post]
    exact inferInstanceAs (IsIso (F.map (S.pin Y e p t)))
  commute e p t a b c d := by
    rw [pin_post]
    simpa only [Functor.map_comp] using! congrArg F.map (y.commute e p t a b c d)

variable {X X' : G.Rep C} {Y Y' : H.Rep C}

def Carry.post (y : S.Carry X Y) (F : C ⥤ D) :
    S.Carry (X.post F) (Y.post F) where
  iso x := F.mapIso (y.iso x)
  isIso e p := by
    have := y.isIso e p
    rw [peg_post]
    infer_instance
  commute e p := by
    rw [peg_post]
    simpa only [Functor.map_comp] using! congrArg F.map (y.commute e p)

def Carry.compare (h : S.Full) (y : S.Carry X Y) (z : S.Carry X' Y) : X ≅ X' :=
  Graph.Rep.isoMk (fun x => y.iso x ≪≫ (z.iso x).symm) (by
    intro x a e
    let p := (h e).some
    have := y.isIso e p
    rw [← cancel_epi ((y.iso x).inv), ← cancel_mono ((z.iso a).hom)]
    simpa using (cancel_epi _).mp ((y.commute e p).trans (z.commute e p).symm))

@[reassoc]
theorem isoAt_hom_nat (e : X' ≅ X) {i j} (f : G.edge i j) :
    X'.map f ≫ (Graph.Rep.isoAt e j).hom =
    (Graph.Rep.isoAt e i).hom ≫ X.map f := e.hom.naturality f

def Carry.left (y : S.Carry X Y) (e : X' ≅ X) : S.Carry X' Y where
  iso x := Graph.Rep.isoAt e x ≪≫ y.iso x
  isIso := y.isIso
  commute a p := by
    rw [← y.commute a p]
    simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc,
      isoAt_hom_nat_assoc, Iso.inv_hom_id_assoc]

@[reassoc]
theorem peg_naturality (S : Signal G H) (e : Y' ≅ Y)
    {x y} (f : G.edge x y) (p : S.paths f) :
    S.peg Y' f p ≫ (Graph.Rep.isoAt e (S.v x)).hom =
      (Graph.Rep.isoAt e (S.v x)).hom ≫ S.peg Y f p := by
  unfold peg
  cases S.den f p
  · simp
  · exact e.hom.naturality _

def Carry.right (y : S.Carry X Y) (e : Y' ≅ Y) : S.Carry X Y' where
  iso x := y.iso x ≪≫ (Graph.Rep.isoAt e _).symm
  isIso {i _} a p := by
    have := y.isIso a p
    let s := Graph.Rep.isoAt e (S.v i)
    rw [← Category.comp_id (S.peg Y' a p), ← s.hom_inv_id,
      peg_naturality_assoc]
    infer_instance
  commute {i j} a p := by
    rw [← cancel_mono (Graph.Rep.isoAt e (S.v j)).hom]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom,
      Category.assoc, peg_naturality_assoc, Iso.inv_hom_id, Category.comp_id,
      isoAt_hom_nat, y.commute]

end Signal
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
