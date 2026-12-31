module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.DeckNetwork
public import OAI.NumberTheory.Langlands.LatticeModifications.Film.Codec

/-! # Agreement through changes of record -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Concourse

open Film Supply _root_.CategoryTheory DG
set_option autoImplicit false

section
variable {G K L : Face}

abbrev Tariff (G : Face) (C : DGCat.{0}) := C.Obj → MvPolynomial G ℂ

def Echo {C D : DGCat.{0}} (f : Tariff G C) (g : Tariff K D) (e : C ⟶ D) : Prop :=
  ∀ ⦃X Y⦄, (e.obj X ≅ Y) → watch (G.route K) (g Y) = f X

lemma watch_watch (s : G ⊆ K) (p) :
    watch (G.route K) (watch (K.route L) p) = watch (G.route L) p := by
  rw [← G.route_comp K L s]
  apply rune_ext
  intro l
  rw [runeAt_watch, map_zero, runeAt_watch, runeAt_watch, map_zero, map_zero, List.map_map]
  rfl

lemma watch_self (p) : watch (G.route G) p = p := by
  rw [Face.route_self]
  apply rune_ext
  intro l
  rw [runeAt_watch,map_zero]
  exact congrArg (fun l => runeAt 0 l p) (List.map_id l)

variable {C D E : DGCat.{0}} {f : Tariff G C} {g : Tariff K D} {h : Tariff L E}
    {a : C ⟶ D} {b : D ⟶ E}

lemma Echo.series (u : Echo f g a) (v : Echo g h b) (s : G ⊆ K) : Echo f h (a ≫ b) := by
  intro X Y i
  rw [← watch_watch s, v ((DMap.objComp _ _ _).symm ≪≫ i)]
  exact u (.refl _)

lemma Echo.first (v : Echo g h b) (u : Echo f h (a ≫ b)) (s : G ⊆ K) :
    Echo f g a := by
  intro X Y i
  rw [← v (Iso.refl (b.obj Y)), watch_watch s]
  exact u (DMap.objComp _ _ _ ≪≫ b.h.mapIso i)

lemma Echo.second {g : Tariff G D} [IsIso a] (u : Echo f g a) (v : Echo f h (a ≫ b)) :
    Echo g h b := by
  intro X Y i
  have j : a.obj ((inv a).obj X) ≅ X := a.hCounit.app X
  rw [v (DMap.objComp _ _ _ ≪≫ b.h.mapIso j ≪≫ i), ← u j, watch_self]

lemma Echo.forced {f' : Tariff G C} (u : Echo f g a) (v : Echo f' g a) : f = f' :=
  funext fun _ => (u (.refl _)).symm.trans (v (.refl _))

lemma Echo.pulled (v : Echo g g (𝟙 _)) (G : Face) (a : C ⟶ D) :
    Echo (G := G) (fun X => watch (G.route K) (g (a.obj X))) g a := by
  intro X Y i
  have t := v (DMap.objId _ _ ≪≫ i)
  rw [watch_self] at t
  rw [t]

end

open ArithmeticIntersections Arith

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Serre.Available.{0}] {W : Palace S} [W.Installed]

abbrev Assignment (x : Concourse W) :=
  ∀ {G} (A : x.Spot G), Tariff G A.venue.C

variable {x : Concourse W}

/-- Harmony on a class of palettes. -/
structure HarmonyOn (V : Face → Prop) (f : Assignment x) : Prop where
  weave {G K} (v : V G) (w : V K) {A : x.Spot G} {B : x.Spot K} :
    A.Weaves B → Echo (f A) (f B) (A.next B)
  walk {G} (v : V G) (t : x.P.Thin G x.ambient)
      {i j} (a : x.Fits G i) (b : x.Fits G j) (l : i.tempo ≤ j.tempo) :
    Echo (f (x.stop t a)) (f (x.stop t b)) (x.walk G i j)

abbrev Harmony := HarmonyOn (x := x) (fun _ => True)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Concourse
