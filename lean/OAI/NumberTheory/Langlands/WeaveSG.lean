module

public import OAI.NumberTheory.Langlands.LatticeModifications.Weaver
public import OAI.NumberTheory.Langlands.LatticeModifications.KitRep.Library
public import OAI.NumberTheory.Langlands.EN.TensPi
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Pulling payloads from tensor categories

In particular we can weave subobjects on any representation in a
right exact tensor category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac SG
open Lab

variable {G : SG}

structure SGMaterial (D : G → Type*) where
  act {A B} : GA A B → D A → D B
  unit : D G.one
  mul {A B} : D A → D B → D (A ⋄₉ B)
  act_id {A} (x : D A) : act (.id A) x = x
  act_seq {A B C} (e : GA A B) (f : GA B C) (x) :
    act (e ≫₉ f) x = act f (act e x)
  act_prod {A B C D} (e : GA A C) (f : GA B D) (x y) :
    act (e ⊗₉ f) (mul x y) = mul (act e x) (act f y)
  act_assoc {A B C} (x : D A) (y : D B) (z : D C) :
    act (.assoc A B C) (mul (mul x y) z) = mul x (mul y z)
  act_swap {A B} (x : D A) (y : D B) :
    act (.braid A B) (mul x y) = mul y x
  act_unit {A} (x : D A) : act (.rUnit A) (mul x unit) = x

variable {K : LabelKit} {D : G → Type*}

def SGMaterial.pull (m : SGMaterial D) (F : SGFun K.groupoid G) :
    Weaver (fun A : Lab K => D (F A)) where
  act e := m.act (F.map e)
  unit := m.act F.unit m.unit
  mul x y := m.act (F.mul _ _) (m.mul x y)
  act_refl {A} x := by rw [show Gate.refl A = GA.id (G := K.groupoid) A from rfl,
    F.map_id,m.act_id]
  act_trans e f x := by rw [← m.act_seq, ← F.map_seq]; rfl
  act_prod e f x y := by
    rw [← m.act_seq,← m.act_prod,← m.act_seq ]
    exact congrArg (fun g => m.act g (m.mul x y)) (F.mul_nat e f).symm
  act_assoc {A B C} x y z := by
    have h := congrArg (fun e => m.act e (m.mul (m.mul x y) z)) (F.assoc A B C)
    simp only [m.act_seq,m.act_prod,m.act_assoc,m.act_id] at h
    exact h
  act_swap {A B} x y := by
    have h := congrArg (fun e => m.act e (m.mul x y)) (F.braid A B)
    simp only [m.act_seq,m.act_swap] at h; exact h
  act_unit {A} x := by
    have h := congrArg (fun e => m.act e (m.mul x m.unit)) (F.runit A)
    simp only [m.act_seq,m.act_prod,m.act_unit,m.act_id] at h; exact h

variable {N : Ac} [Abel N] [Tensor N] [TensorRightExact N]

def sgSub (N : Ac) [Abel N] [Tensor N] [TensorRightExact N] :
    SGMaterial (G := N.core) (fun X => Sb (C := N) X) where
  act f := f.hom.push
  unit := ⊤
  mul := Sb.tensor
  act_id x := Mor.aid_push x
  act_seq f g x := Mor.seq_push f.hom g.hom x
  act_prod f g x y := Sb.push_tensor f.hom g.hom x y
  act_assoc x y z := Sb.assoc_push_tensor x y z
  act_swap := Sb.braid_push_tensor
  act_unit := Sb.runit_push_tensor

def KitRep.sub (R : KitRep K N) : Weaver (fun A : Lab K => Sb (R.wire A)) :=
  (sgSub N).pull R

namespace KitRep
variable (R : KitRep K N) {A B : Lab K}

abbrev tensIso (R : KitRep K N) (A B : Lab K) :
    IsoA (R.wire A ⊗ₒ R.wire B) (R.wire (A.prod B)) :=
  R.mul A B

lemma sub_mul (x y) :
    R.sub.mul x y = (R.tensIso A B).sub (x.tensor y) := rfl

lemma sub_act (e : Gate A B) (x) : R.sub.act e x = (R.gate e).sub x := rfl

lemma sub_unit : R.sub.unit = ⊤ :=
  map_top ((show IsoA (tUnit N) (R.wire K.unit) from R.unit).sub)

variable {ι : Type*} [Fintype ι] {L} {Y : ι → Lab K} (p : Parts L Y)

lemma mono : Monotone (R.sub.weave p) := by
  intro x y h
  refine R.sub.weave_induct₂ R.sub p x y (fun _ _ a b => a ≤ b) le_rfl ?_ ?_
  · intro i _ _ _ _ _ ih
    rw [R.sub_mul,R.sub_mul]
    exact (R.tensIso ..).sub.monotone (Sb.tensor_mono (h i) ih)
  · intro _ _ _ e _ _ ih
    rw [R.sub_act, R.sub_act]
    exact (R.gate e).sub.monotone ih

lemma sub_top : R.sub.weave p ⊤ = ⊤ := by
  refine R.sub.weave_induct p ⊤ (fun _ _ a => a = ⊤) R.sub_unit ?_ ?_
  · intro i _ _ _ _ ih
    rw [R.sub_mul,ih, Pi.top_apply, Sb.top_tensor_top, map_top]
  · intro _ _ _ e _ ih
    rw [R.sub_act,ih,map_top]

end KitRep

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.EN
open LatticeModifications Lab

variable {K : LabelKit} (G : Geo K)

def Geo.weaver : Weaver (State G) where
  unit := 0
  mul := tens
  act := push
  act_refl := G.act_refl
  act_trans := G.act_trans
  act_prod := G.act_prod
  act_assoc := G.act_assoc
  act_swap := G.act_swap
  act_unit := G.act_unit

lemma Geo.weaver_unit : G.weaver.unit = 0 := rfl
lemma Geo.weaver_mul {A B} (x : State G A) (y : State G B) : G.weaver.mul x y = x ⊗ₑ y := rfl
lemma Geo.weaver_act {A B} (e : Gate A B) (x : State G A) : G.weaver.act e x = push e x := rfl

variable {I : Type*}

def Geo.weaver_tileMap : G.weaver.Tiles I →* Canvas G I where
  toFun := Quotient.lift (fun t => tile t.f t.x)
    (fun _ _ h => tile_eq_tile.mpr h)
  map_one' := rfl
  map_mul' := by intro a b; cases a; cases b; rfl

lemma Geo.weaver_tileMap_tile {A : Lab K} (f : I → A) (x : State G A) :
    G.weaver_tileMap (G.weaver.tile f x) = tile f x := rfl

lemma Geo.weaver_weave {ι : Type*} [Fintype ι] {L} {Y : ι → Lab K}
    (p : Parts L Y) (x : ∀ i, State G (Y i)) :
    G.weaver.weave p x = tensPi p x := by
  rw [← tile_id_eq,tile_id_tensPi]
  simpa only [map_prod, Geo.weaver_tileMap_tile,id_eq] using
    congrArg G.weaver_tileMap (G.weaver.tile_weave p x id)

end OAI.NumberTheory.Langlands.EN
