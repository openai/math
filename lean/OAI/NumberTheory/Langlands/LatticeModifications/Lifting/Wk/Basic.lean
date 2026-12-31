module

public import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Category of weak module functors

`Wk S T` additive category. `af` underlying functor;
`app` components of morphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ActionA

variable {A C D E : Ac.{0}} [Tensor A]
variable {S : ActionA C A} {T : ActionA D A} {U : ActionA E A}

namespace Wk

structure Ob (S : ActionA C A) (T : ActionA D A) extends AF C D where
  move : ∀ X a, IsoA (T (obj X) a) (obj (S X a))
  square : ∀ {X Y a b} (f : Mor X Y) (g : Mor a b),
    T.map (map f) g ≫ₐ (move Y b).hom = (move X a).hom ≫ₐ map (S.map f g)

def arrows (F G : Ob S T) : AddSubgroup (AT F.toAF G.toAF) where
  carrier := {t | ∀ X a,
    (T.right a).map (t.app X) ≫ₐ (G.move X a).hom =
      (F.move X a).hom ≫ₐ t.app (S X a)}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun ht hu X a => by simp [Mor.add_seq, Mor.seq_add, ht X a, hu X a]
  neg_mem' := fun ht X a => by simp [ht X a]

def zero : Ob S T where
  obj _ := 0
  map _ := 0
  map_aid _ := (Mor.aid_zero _).symm
  map_seq := by simp
  map_add := by simp
  move _ a := (T.right a).zeroIso
  square _ _ := by
    rw [Mor.seq_zero]
    change _ ≫ₐ 0 = _
    rw [Mor.seq_zero]

section

variable (F G : Ob S T)

def plusMove (X : C) (a : A) :
    IsoA (T (bip (F.obj X) (G.obj X)) a)
      (bip (F.obj (S X a)) (G.obj (S X a))) :=
  ((T.right a).bipIso _ _).trans (bip.iso (F.move X a) (G.move X a))

theorem plus_fst (X : C) (a : A) :
    (plusMove F G X a).hom ≫ₐ bip.fst =
      T.map bip.fst (aid a) ≫ₐ (F.move X a).hom := by
  simp only [plusMove, IsoA.trans, bip.iso, Mor.seq_assoc, bip.map_fst,
    AF.bipIso_hom_fst_seq]
  rfl

theorem plus_snd (X : C) (a : A) :
    (plusMove F G X a).hom ≫ₐ bip.snd =
      T.map bip.snd (aid a) ≫ₐ (G.move X a).hom := by
  simp only [plusMove, IsoA.trans, bip.iso, Mor.seq_assoc, bip.map_snd,
    AF.bipIso_hom_snd_seq]
  rfl

theorem plus_inl (X : C) (a : A) :
    (T.right a).map bip.inl ≫ₐ (plusMove F G X a).hom =
      (F.move X a).hom ≫ₐ bip.inl := by
  simp [plusMove, IsoA.trans, bip.iso]

theorem plus_inr (X : C) (a : A) :
    (T.right a).map bip.inr ≫ₐ (plusMove F G X a).hom =
      (G.move X a).hom ≫ₐ bip.inr := by
  simp [plusMove, IsoA.trans, bip.iso]


def plus : Ob S T where
  obj X := bip (F.obj X) (G.obj X)
  map f := bip.map (F.map f) (G.map f)
  map_aid := by simp
  map_seq := by simp [bip.map_seq_map]
  map_add _ _ := by apply bip.ext_in <;> simp [Mor.add_seq, Mor.seq_add]
  move := plusMove F G
  square {X Y a b} f g := by
    apply bip.ext_in
    · have h := T.map_seq (bip.fst (X := F.obj X) (Y := G.obj X)) (F.map f) (aid a) g
      rw [Mor.aid_seq] at h
      rw [Mor.seq_assoc, plus_fst, ← Mor.seq_assoc, ← T.map_seq, Mor.seq_aid, bip.map_fst,
        h, Mor.seq_assoc, F.square, Mor.seq_assoc, bip.map_fst, ← Mor.seq_assoc _ bip.fst,
        plus_fst, Mor.seq_assoc]
    · have h := T.map_seq (bip.snd (X := F.obj X) (Y := G.obj X)) (G.map f) (aid a) g
      rw [Mor.aid_seq] at h
      rw [Mor.seq_assoc, plus_snd, ← Mor.seq_assoc, ← T.map_seq, Mor.seq_aid, bip.map_snd,
        h, Mor.seq_assoc, G.square, Mor.seq_assoc, bip.map_snd, ← Mor.seq_assoc _ bip.snd,
        plus_snd, Mor.seq_assoc]

def fst : arrows (plus F G) F :=
  ⟨⟨fun _ => bip.fst, fun _ => bip.map_fst ..⟩, fun X a => (plus_fst F G X a).symm⟩

def snd : arrows (plus F G) G :=
  ⟨⟨fun _ => bip.snd, fun _ => bip.map_snd ..⟩, fun X a => (plus_snd F G X a).symm⟩

def inl : arrows F (plus F G) :=
  ⟨⟨fun _ => bip.inl, fun _ => (bip.inl_map ..).symm⟩, plus_inl F G⟩

def inr : arrows G (plus F G) :=
  ⟨⟨fun _ => bip.inr, fun _ => (bip.inr_map ..).symm⟩, plus_inr F G⟩

end
end Wk

def Wk (S : ActionA C A) (T : ActionA D A) : Ac where
  Carrier := Wk.Ob S T
  Hom F G := Wk.arrows F G
  id _ := ⟨AT.id _, fun _ _ => by simp⟩
  seq t u := ⟨t.val.seq u.val, fun X a => by
    rw [AT.seq_app, AT.seq_app, AF.map_seq, Mor.seq_assoc, u.property X a, ← Mor.seq_assoc,
      t.property X a, Mor.seq_assoc]⟩
  id_seq _ := Subtype.ext (AT.id_seq _)
  seq_id _ := Subtype.ext (AT.seq_id _)
  seq_assoc _ _ _ := Subtype.ext (AT.seq_assoc ..)
  add_seq _ _ _ := Subtype.ext (AT.add_seq ..)
  seq_add _ _ _ := Subtype.ext (AT.seq_add ..)
  zero := Wk.zero
  id_zero := Subtype.ext (AT.ext (fun _ => Mor.aid_zero D))
  plus := Wk.plus
  fst := Wk.fst _ _
  snd := Wk.snd _ _
  inl := Wk.inl _ _
  inr := Wk.inr _ _
  inl_fst _ _ := Subtype.ext (AT.ext (fun _ => bip.inl_fst ..))
  inl_snd _ _ := Subtype.ext (AT.ext (fun _ => bip.inl_snd ..))
  inr_fst _ _ := Subtype.ext (AT.ext (fun _ => bip.inr_fst ..))
  inr_snd _ _ := Subtype.ext (AT.ext (fun _ => bip.inr_snd ..))
  total _ _ := Subtype.ext (AT.ext (fun _ => bip.total ..))

namespace Wk

variable {F G H : Wk S T}

@[instance_reducible]
def af (F : Wk S T) : AF C D := Ob.toAF F

@[instance_reducible]
def move (F : Wk S T) (X : C) (a : A) : IsoA (T (af F X) a) (af F (S X a)) :=
  Ob.move F X a

theorem square (F : Wk S T) {X Y a b} (f : Mor X Y) (g : Mor a b) :
    T.map ((af F).map f) g ≫ₐ (move F Y b).hom =
      (move F X a).hom ≫ₐ (af F).map (S.map f g) :=
  Ob.square F f g

def app (t : Mor F G) (X : C) : Mor (af F X) (af G X) := t.1.app X

theorem nat (t : Mor F G) {X Y} (f : Mor X Y) :
    (af F).map f ≫ₐ app t Y = app t X ≫ₐ (af G).map f :=
  t.1.natural f

theorem over (t : Mor F G) (X a) :
    T.map (app t X) (aid a) ≫ₐ (move G X a).hom =
      (move F X a).hom ≫ₐ app t (S X a) :=
  t.2 X a

def mk (t : ∀ X, Mor (af F X) (af G X))
    (nat : ∀ {X Y} (f : Mor X Y), (af F).map f ≫ₐ t Y = t X ≫ₐ (af G).map f)
    (over : ∀ X a,
      T.map (t X) (aid a) ≫ₐ (move G X a).hom =
      (move F X a).hom ≫ₐ t (S X a)) :
    Mor F G :=
  ⟨⟨t, nat⟩, over⟩

theorem ext {t u : Mor F G} (h : ∀ X, app t X = app u X) : t = u :=
  Subtype.ext (AT.ext h)

@[simp] theorem app_aid (F : Wk S T) (X : C) :
    app (aid F) X = aid (af F X) := rfl

@[simp] theorem app_seq (t : Mor F G) (u : Mor G H) (X : C) :
    app (t ≫ₐ u) X = app t X ≫ₐ app u X := rfl

@[simp] theorem app_zero (F G : Wk S T) (X : C) :
    app (0 : Mor F G) X = 0 := rfl

@[simp] theorem app_add (t u : Mor F G) (X : C) :
    app (t + u) X = app t X + app u X := rfl

def eval (X : C) : AF (Wk S T) D where
  obj F := af F X
  map t := app t X
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

def iso (e : ∀ X, IsoA (af F X) (af G X))
    (nat : ∀ {X Y} (f : Mor X Y), (af F).map f ≫ₐ (e Y).hom = (e X).hom ≫ₐ (af G).map f)
    (over : ∀ X a,
      T.map (e X).hom (aid a) ≫ₐ (move G X a).hom =
      (move F X a).hom ≫ₐ (e (S X a)).hom) : IsoA F G where
  hom := mk _ nat over
  inv := mk _ ((⟨e, nat⟩ : AI (af F) (af G)).inv_natural) (fun X a => by
    apply (e _).hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc, ← over, ← Mor.seq_assoc, ← T.map_seq, (e _).inv_hom,
      Mor.aid_seq, T.map_aid, Mor.aid_seq, Mor.seq_assoc, (e _).inv_hom, Mor.seq_aid])
  hom_inv := ext fun X => (e X).hom_inv
  inv_hom := ext fun X => (e X).inv_hom

structure Strong (F : Wk S T) : Prop where
  assoc : ∀ X a b,
    T.map (move F X a).hom (aid b) ≫ₐ
      (move F _ _).hom ≫ₐ (af F).map (S.assoc X a b).hom =
    (T.assoc _ _ _).hom ≫ₐ (move F _ _).hom
  unit : ∀ X,
    (move F X _).hom ≫ₐ (af F).map (S.unit X).hom = (T.unit _).hom

def mod (F : Wk S T) (h : Strong F) : ModFun S T :=
  ⟨af F, move F, square F, h.assoc, h.unit⟩

def ofMod (f : ModFun S T) : Wk S T := ⟨f.toAF, f.move, f.natural⟩

theorem strong_ofMod (f : ModFun S T) : Strong (ofMod f) := ⟨f.assoc, f.unit⟩

/-- Composite agrees definitionally with module-functor composition on
underlying moves. -/
@[instance_reducible]
def seq (F : Wk S T) (I : Wk T U) : Wk S U :=
  ⟨(af F).seq (af I),
    fun X a => (move I (af F X) a).trans ((af I).iso (move F X a)),
    fun f g => by
      dsimp only [AF.seq, IsoA.trans, AF.iso]
      rw [← Mor.seq_assoc, square, Mor.seq_assoc, ← AF.map_seq, square, AF.map_seq,
          Mor.seq_assoc]⟩

@[instance_reducible]
def post (I : Wk T U) : AF (Wk S T) (Wk S U) where
  obj F := seq F I
  map {F G} t := mk (fun X => (af I).map (app t X)) (fun f => by
    change (af I).map ((af F).map f) ≫ₐ _ = _ ≫ₐ (af I).map ((af G).map f)
    rw [← AF.map_seq, ← AF.map_seq, nat]) (fun X a => by
    change _ ≫ₐ (move I _ a).hom ≫ₐ (af I).map (move G X a).hom =
      ((move I _ a).hom ≫ₐ (af I).map (move F X a).hom) ≫ₐ _
    rw [← Mor.seq_assoc, square, Mor.seq_assoc, ← AF.map_seq, over, AF.map_seq,
      Mor.seq_assoc])
  map_aid F := ext fun _ => (af I).map_aid _
  map_seq _ _ := ext fun _ => (af I).map_seq _ _
  map_add _ _ := ext fun _ => (af I).map_add _ _

/-- Acting on a fixed object. -/
@[instance_reducible]
def orbit (S : ActionA C A) (X : C) : Wk (regular A) S :=
  ⟨S.left X, S.assoc X, fun g h => S.assoc_nat (aid X) g h⟩

end Wk
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
