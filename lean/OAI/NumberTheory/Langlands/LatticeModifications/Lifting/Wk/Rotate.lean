module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Wk.Basic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Rotation of weak functors

Given F ∈ Wk S T and X in the source, `slot F X` is the functor
a ↦ F(S X a). This operation produces a strictification allowing coherent
joining even when original moves do not obey associativity or unit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

namespace Wk

open CategoryTheory.Langlands

open ActionA

variable {A C D E : Ac.{0}} [Tensor A]
variable {S : ActionA C A} {T : ActionA D A} {U : ActionA E A}

abbrev Strict (T : ActionA D A) := Wk (regular A) T

@[instance_reducible]
def slot (F : Wk S T) (X : C) : Strict T := seq (orbit S X) F

variable {F G : Wk S T} {X Y : C}

def onSlot (F : Wk S T) (f : Mor X Y) : Mor (slot F X) (slot F Y) :=
  (post F).map <| mk (fun a => S.map f (aid a))
    (fun g => by
      change S.map (aid X) g ≫ₐ _ = _ ≫ₐ S.map (aid Y) g
      rw [← S.map_seq, ← S.map_seq]; simp)
    (fun a b => by
      have h := S.assoc_nat f (aid a) (aid b)
      rw [tMap_aid] at h
      exact h)

def intoSlot (t : Mor F G) (X : C) : Mor (slot F X) (slot G X) :=
  mk (fun a => app t (S X a))
    (fun g => nat t (S.map (aid X) g))
    (fun a b => by
      change _ ≫ₐ (move G _ _).hom ≫ₐ (af G).map (S.assoc ..).hom =
        ((move F _ _).hom ≫ₐ (af F).map (S.assoc ..).hom) ≫ₐ _
      rw [← Mor.seq_assoc, over, Mor.seq_assoc, Mor.seq_assoc]
      exact congrArg (_ ≫ₐ ·) (nat t (S.assoc X a b).hom).symm)

@[instance_reducible]
def slotFun (F : Wk S T) : AF C (Strict T) where
  obj := slot F
  map := onSlot F
  map_aid X := ext fun a => by
    change (af F).map (S.map (aid X) (aid a)) = aid _
    rw [S.map_aid, AF.map_aid]
  map_seq f g := ext fun a => by
    change (af F).map (S.map (f ≫ₐ g) (aid a)) =
      (af F).map (S.map f (aid a)) ≫ₐ (af F).map (S.map g (aid a))
    rw [← AF.map_seq, ← S.map_seq, Mor.aid_seq]
  map_add f g := ext fun a => by
    change (af F).map (S.map (f + g) (aid a)) =
      (af F).map (S.map f (aid a)) + (af F).map (S.map g (aid a))
    rw [S.add_map, AF.map_add]

theorem slot_nat (t : Mor F G) (f : Mor X Y) :
    onSlot F f ≫ₐ intoSlot t Y = intoSlot t X ≫ₐ onSlot G f :=
  ext fun a => nat t (S.map f (aid a))

@[instance_reducible]
def slotBi : BiAF (Wk S T) C (Strict T) :=
  BiAF.ofAT slotFun (fun t => ⟨intoSlot t, slot_nat t⟩)
    (fun _ _ => ext fun _ => rfl)
    (fun _ _ _ => ext fun _ => rfl)
    (fun _ _ _ => ext fun _ => rfl)

def swap (h : S.Coherent) (F : Wk S T) (X : C) (a : A) :
    IsoA (slot F (S X a)) (slot (slot F X) a) :=
  iso (fun b => (af F).iso (S.assoc X a b))
    (fun {b b'} g => by
      change (af F).map _ ≫ₐ (af F).map _ = (af F).map _ ≫ₐ (af F).map _
      rw [← AF.map_seq, ← AF.map_seq]
      have e := S.assoc_nat (aid X) (aid a) g
      rw [S.map_aid] at e
      exact congrArg (af F).map e)
    (fun b c => by
      -- monoidal transformation
      change T.map ((af F).map (S.assoc X a b).hom) (aid c) ≫ₐ
        ((move F _ _).hom ≫ₐ (af F).map (S.assoc X (a ⊗ₒ b) c).hom) ≫ₐ
          (af F).map (S.map (aid X) (tAssoc a b c).hom) =
        ((move F _ _).hom ≫ₐ (af F).map (S.assoc (S X a) b c).hom) ≫ₐ
          (af F).map (S.assoc X a (b ⊗ₒ c)).hom
      rw [Mor.seq_assoc, ← Mor.seq_assoc, square, Mor.seq_assoc, ← AF.map_seq _ (S.assoc ..).hom,
        ← AF.map_seq, h.pentagon, AF.map_seq, Mor.seq_assoc])

theorem app_map (t : Mor F G) (f : Mor X Y) (a : A) :
    app (slotBi.map t f) a =
      app t (S X a) ≫ₐ (af G).map (S.map f (aid a)) := rfl

theorem app_on (F : Wk S T) (f : Mor X Y) (a : A) :
    app (onSlot F f) a = (af F).map (S.map f (aid a)) := rfl

theorem app_map_id (t : Mor F G) (X : C) (a : A) :
    app (slotBi.map t (aid X)) a = app t (S X a) := by
  rw [app_map, S.map_aid, AF.map_aid, Mor.seq_aid]

theorem map_on (F : Wk S T) (f : Mor X Y) :
    slotBi.map (aid F) f = onSlot F f := ext fun _ => by rw [app_map, app_aid, Mor.aid_seq, app_on]

theorem swap_nat (h : S.Coherent) (t : Mor F G) (f : Mor X Y) {a b} (g : Mor a b) :
    slotBi.map (slotBi.map t f) g ≫ₐ (swap h G Y b).inv =
      (swap h F X a).inv ≫ₐ slotBi.map t (S.map f g) := by
  apply IsoA.inv_natural
  apply ext
  intro c
  rw [app_seq, app_seq, app_map, app_map, app_map]
  change (_ ≫ₐ _) ≫ₐ (af G).map (S.assoc Y b c).hom =
    (af F).map (S.assoc X a c).hom ≫ₐ
      (app t (S X (a ⊗ₒ c)) ≫ₐ (af G).map (S.map f (aid (a ⊗ₒ c)))) ≫ₐ
      (af G).map (S.map (aid Y) (g ▷ₐ c))
  rw [Mor.seq_assoc, ← AF.map_seq, S.assoc_nat, AF.map_seq, Mor.seq_assoc (app t _)
      ((af G).map (S.map f _)), ← AF.map_seq _ (S.map f _), ← S.map_seq, Mor.aid_seq,
      Mor.seq_aid, ← Mor.seq_assoc ((af F).map _), nat, Mor.seq_assoc]

def out (F : Strict T) : IsoA (slot F (tUnit A)) F :=
  iso (fun a => (af F).iso (tLUnit a))
    (fun g => by
      change (af F).map (tUnit A ◁ₐ g) ≫ₐ (af F).map _ = (af F).map _ ≫ₐ _
      rw [← AF.map_seq, ← AF.map_seq, tLUnit_nat])
    (fun a b => by
      change T.map ((af F).map (tLUnit a).hom) (aid b) ≫ₐ _ =
        ((move F _ _).hom ≫ₐ (af F).map (tAssoc (tUnit A) a b).hom) ≫ₐ
          (af F).map (tLUnit (a ⊗ₒ b)).hom
      erw [Mor.seq_assoc, ← AF.map_seq, tAssoc_tLUnit]
      exact square F _ _)

@[instance_reducible]
def strictAction (T : ActionA D A) : ActionA (Strict T) A where
  toBiAF := slotBi
  assoc F a b := (swap (regular_coherent A) F a b).symm
  assoc_nat t f g := swap_nat (regular_coherent A) t f g
  unit := out
  unit_nat t := ext fun a => by
    rw [app_seq, app_seq, app_map_id]
    exact (nat t (tLUnit a).hom).symm

/-- Rotation as an additive functor. -/
@[instance_reducible]
def rotate (h : S.Coherent) (T : ActionA D A) :
    AF (Wk S T) (Wk S (strictAction T)) where
  obj F := ⟨slotFun F, fun X a => (swap h F X a).symm,
    fun f g => by
      have e := swap_nat h (aid F) f g
      rw [map_on, map_on] at e
      exact e⟩
  map t := mk (intoSlot t) (slot_nat t) fun X a => by
    have e := swap_nat h t (aid X) (aid a)
    rw [S.map_aid, show slotBi.map t (aid X) = intoSlot t X from
      ext fun _ => app_map_id t X _, show slotBi.map t (aid (S X a)) = intoSlot t (S X a) from
      ext fun _ => app_map_id t _ _] at e
    exact e
  map_aid _ := ext fun _ => ext fun _ => rfl
  map_seq _ _ := ext fun _ => ext fun _ => rfl
  map_add _ _ := ext fun _ => ext fun _ => rfl

private theorem pent_turn {x y z w v : C} (a : Mor x y) (b : IsoA v w) (c : IsoA x v)
    (d : IsoA z w) (e : IsoA y z)
    (h : a ≫ₐ e.hom ≫ₐ d.hom = c.hom ≫ₐ b.hom) :
    b.inv ≫ₐ c.inv ≫ₐ a = d.inv ≫ₐ e.inv := by
  apply e.hom_isIso.cancel_right.mp
  apply d.hom_isIso.cancel_right.mp
  simp [h]

theorem strong_rotate (h : S.Coherent) (F : Wk S T) :
    Strong (rotate h T F) where
  assoc X a b := by
    apply ext; intro c
    change app (slotBi.map (swap h F X a).inv (aid b) ≫ₐ _) c = _
    rw [app_seq, app_map_id]
    change
      (af F).map (S.assoc X a (b ⊗ₒ c)).inv ≫ₐ
        (af F).map (S.assoc (S X a) b c).inv ≫ₐ
        (af F).map (S.map (S.assoc X a b).hom (aid c)) =
      (af F).map (S.map (aid X) (tAssoc a b c).inv) ≫ₐ
        (af F).map (S.assoc X (a ⊗ₒ b) c).inv
    simp only [← AF.map_seq]
    exact congrArg (af F).map
      (pent_turn _ _ _ ((S.left X).iso (tAssoc a b c)) _ (h.pentagon X a b c))
  unit X := by
    apply ext; intro a
    change (af F).map (S.assoc X (tUnit A) a).inv ≫ₐ
        (af F).map (S.map (S.unit X).hom (aid a)) =
      (af F).map (S.map (aid X) (tLUnit a).hom)
    rw [← AF.map_seq, ← h.triangle, IsoA.inv_hom_seq]

variable {F G : Strict T}

/-- A weak functor on coefficients behaves like tensoring with a
single object, up to natural isomorphism. -/
def fromUnit (F : Strict T) (a : A) : IsoA (T (af F (tUnit A)) a) (af F a) :=
  (move F (tUnit A) a).trans ((af F).iso (tLUnit a))

theorem fromUnit_nat (F : Strict T) {a b} (g : Mor a b) :
    T.map (aid _) g ≫ₐ (fromUnit F b).hom =
      (fromUnit F a).hom ≫ₐ (af F).map g := by
  have e := square F (aid (tUnit A)) g
  rw [AF.map_aid] at e
  dsimp only [fromUnit, IsoA.trans, AF.iso]
  rw [← Mor.seq_assoc, e, Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq, ← AF.map_seq]
  congr 2
  exact tLUnit_nat g

theorem fromUnit_over (t : Mor F G) (a) :
    T.map (app t (tUnit A)) (aid a) ≫ₐ (fromUnit G a).hom =
      (fromUnit F a).hom ≫ₐ app t a := by
  dsimp only [fromUnit, IsoA.trans, AF.iso]
  rw [← Mor.seq_assoc, over, Mor.seq_assoc, Mor.seq_assoc]
  exact congrArg (_ ≫ₐ ·) (nat t (tLUnit a).hom).symm

theorem fromUnit_square (t : Mor F G) {a b} (g : Mor a b) :
    T.map (app t (tUnit A)) g ≫ₐ (fromUnit G b).hom =
      (fromUnit F a).hom ≫ₐ app t a ≫ₐ (af G).map g := by
  have h := T.map_seq (app t (tUnit A)) (aid _) (aid a) g
  rw [Mor.seq_aid, Mor.aid_seq] at h
  rw [h, Mor.seq_assoc, fromUnit_nat, ← Mor.seq_assoc, fromUnit_over, Mor.seq_assoc]

def evalMove (T : ActionA D A) :
    BiAI (T.pre (eval (S := regular A) (T := T) (tUnit A)) (AF.id A))
      ((strictAction T).post (eval (tUnit A))) where
  app F a := (fromUnit F a).trans ((af F).iso (tRUnit a).symm)
  natural {F G a b} t g := by
    change
      T.map (app t (tUnit A)) g ≫ₐ
        (fromUnit G b).hom ≫ₐ (af G).map (tRUnit b).inv =
      ((fromUnit F a).hom ≫ₐ (af F).map (tRUnit a).inv) ≫ₐ
        app t (a ⊗ₒ tUnit A) ≫ₐ (af G).map (g ▷ₐ tUnit A)
    rw [← Mor.seq_assoc, fromUnit_square, Mor.seq_assoc, Mor.seq_assoc,
        ← AF.map_seq, tRUnit_inv_nat, AF.map_seq, Mor.seq_assoc,
        ← Mor.seq_assoc ((af F).map _), nat, Mor.seq_assoc]

end Wk
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
