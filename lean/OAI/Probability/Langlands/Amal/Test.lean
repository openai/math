module

public import OAI.Probability.Langlands.Amal.Alg.Pair
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.ActionA.RestrictCoherent
import OAI.NumberTheory.Langlands.ActionA.Orbit
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.CategoryTheory.Langlands.ArrowRank

/-!
# Environments

A concrete action of the slot operators in some tensor category.
Evaluation of slot algebra arrows, at arbitrary coefficient extension.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.Probability.Langlands.Amal

open scoped Ac

/-- Monoid action, in time order (product means first the left factor acts then
the right). -/
structure Env (E : Type) [Monoid E] (B : Ac.{0}) where
  obj : B
  act : E → Mor obj obj
  one : act 1 = aid obj
  mul (e d : E) : act (e*d) = act e ≫ₐ act d

namespace Env

attribute [simp] one

open Alg

variable {E D : Type} [Monoid E] [Monoid D] {A B C : Ac.{0}} (T : Env E B)

@[instance_reducible] def pull (u : D →* E) : Env D B where
  obj := T.obj
  act d := T.act (u d)
  one := by simp
  mul := by simp [mul]

@[simp] theorem obj_pull (u : D →* E) : (T.pull u).obj = T.obj := rfl

@[simp] theorem act_pull (u : D →* E) (d) : (T.pull u).act d = T.act (u d) := rfl

@[instance_reducible] def thru (F : AF B C) : Env E C where
  obj := F T.obj
  act e := F.map (T.act e)
  one := by simp
  mul := by simp [mul, AF.map_seq]

@[simp] theorem obj_thru (F : AF B C) : (T.thru F).obj = F T.obj := rfl

@[simp] theorem act_thru (F : AF B C) (e) : (T.thru F).act e = F.map (T.act e) := rfl

def Inter (R : Env E B) (f : Mor T.obj R.obj) : Prop :=
  ∀ e, T.act e ≫ₐ f = f ≫ₐ R.act e

@[instance_reducible] def plus (R : Env E B) : Env E B where
  obj := bip T.obj R.obj
  act e := bip.map (T.act e) (R.act e)
  one := by simp
  mul := by simp [mul, bip.map_seq_map]

@[simp] theorem obj_plus (R : Env E B) : (T.plus R).obj = bip T.obj R.obj := rfl

@[simp] theorem act_plus (R : Env E B) (e) :
    (T.plus R).act e = bip.map (T.act e) (R.act e) := rfl

section
variable [Tensor B]

@[instance_reducible] def left (X : B) : Env E B :=
  T.thru (tLeft X)

@[simp] theorem obj_left (X : B) : (T.left X).obj = X ⊗ₒ T.obj := rfl

@[simp] theorem act_left (X : B) (e) : (T.left X).act e = X ◁ₐ T.act e := rfl

@[instance_reducible] def right (X : B) : Env E B :=
  T.thru (tRight X)

@[simp] theorem obj_right (X : B) : (T.right X).obj = T.obj ⊗ₒ X := rfl

@[simp] theorem act_right (X : B) (e) : (T.right X).act e = T.act e ▷ₐ X := rfl

theorem inter_braid (X : B) :
    (T.left X).Inter (T.right X) (tBraid X T.obj).hom :=
  fun _ => tBraid_nat _ _

end


variable [Tensor A] [Tensor B] (j : TFun A B)
    {X Y Z X' Y' Z' : A}

@[instance_reducible] def evalAF : AF (Alg E A) B :=
  Alg.functor (fun X => T.obj ⊗ₒ j X) (fun e a => T.act e ⊗ₐ j.map a)
    (by simp [tMap_add]) (by simp) (by simp [mul, tMap_seq_tMap, AF.map_seq])

def eval (f : Arr E X Y) : Mor (T.obj ⊗ₒ j X) (T.obj ⊗ₒ j Y) :=
  (T.evalAF j).map f

theorem evalAF_map (f : Arr E X Y) : (T.evalAF j).map f = T.eval j f := rfl

@[simp] theorem eval_atom (e : E) (a : Mor X Y) :
    T.eval j (atom e a) = T.act e ⊗ₐ j.map a := by
  unfold eval evalAF
  rw [Alg.functor_atom]

@[simp] theorem eval_add (f g : Arr E X Y) :
    T.eval j (f + g) = T.eval j f + T.eval j g :=
  (T.evalAF j).map_add f g

@[simp] theorem eval_seq (f : Arr E X Y) (g : Arr E Y Z) :
    T.eval j (f ≫ₐ g) = T.eval j f ≫ₐ T.eval j g :=
  (T.evalAF j).map_seq f g

@[simp] theorem eval_aid :
    T.eval j (aid (Alg.obj E X)) = aid _ :=
  (T.evalAF j).map_aid _

theorem eval_push (u : D →* E) (f : Arr D X Y) :
    T.eval j (push u f) = (T.pull u).eval j f := by
  induction f using Alg.ind <;> simp [*]

theorem Inter.eval {T R : Env E B} {a : Mor T.obj R.obj} (ha : T.Inter R a)
    (f : Arr E X Y) :
    T.eval j f ≫ₐ a ▷ₐ j Y = a ▷ₐ j X ≫ₐ R.eval j f := by
  induction f using Alg.ind with
  | add => simp [*, Mor.add_seq, Mor.seq_add]
  | atom => simp [tMap_seq_tMap, ha _]

theorem eval_left (P : B) (f : Arr E X Y) :
    (T.left P).eval j f ≫ₐ (tAssoc ..).hom =
    (tAssoc ..).hom ≫ₐ P ◁ₐ T.eval j f := by
  induction f using Alg.ind with
  | add => simp [*, Mor.add_seq, Mor.seq_add, tMap_add]
  | atom => simp [tAssoc_nat]

open ActionA

def move (X Y : A) :
    IsoA ((T.obj ⊗ₒ j X) ⊗ₒ j Y) (T.obj ⊗ₒ j (X ⊗ₒ Y)) :=
  ((regular B).restrict j).assoc T.obj X Y

theorem move_nat (f : Arr E X X') (g : Mor Y Y') :
    T.eval j f ⊗ₐ j.map g ≫ₐ (T.move j _ _).hom =
      (T.move j _ _).hom ≫ₐ T.eval j (pair f (atom 1 g)) := by
  induction f using Alg.ind with
  | add => simp [*, add_pair, Mor.add_seq, Mor.seq_add, add_tMap]
  | atom e a =>
    rw [eval_atom, pair_atom, mul_one, eval_atom]
    exact ((regular B).restrict j).assoc_nat (T.act e) a g

@[instance_reducible] def evalMod :
    ModFun (Alg.action E A) ((regular B).restrict j) where
  toAF := T.evalAF j
  move U := T.move j (Alg.base U)
  natural f g := T.move_nat j f g
  assoc U X Y := by
    cases U using Alg.objInd with
    | obj Z =>
    change _ ≫ₐ _ ≫ₐ T.eval j (atom 1 (tAssoc Z X Y).hom) = _
    rw [eval_atom, one]
    exact ((regular_coherent B).restrict j).pentagon T.obj Z X Y
  unit U := by
    cases U using Alg.objInd with
    | obj Z =>
    change _ ≫ₐ T.eval j (atom 1 (tRUnit Z).hom) = _
    rw [eval_atom, one]
    exact (orbitLeft _ ((regular_coherent B).restrict j) T.obj).unit Z

end Env

end OAI.Probability.Langlands.Amal

/-!
# Test ranks
-/

namespace OAI.Probability.Langlands.Amal

open scoped Ac

open Alg

structure World (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] where
  B : Ac.{0}
  [tensor : Tensor B]
  [abel : Abel B]
  [measured : Measured B]
  [tensorMeasured : TensorMeasured B]
  j : TFun A B
  scales : j.toAF.Scales 1

attribute [instance] World.tensor World.abel World.measured World.tensorMeasured

@[instance_reducible] def World.self (A : Ac.{0}) [Tensor A] [Abel A] [Measured A]
    [TensorMeasured A] : World A where
  B := A
  j := .id A
  scales := AF.scales_id A

@[ext]
structure Test (E : Type) [Monoid E] (A : Ac.{0}) [Abel A] [Measured A] where
  obj : A
  len_one : len A obj = 1
  f : Arr E obj obj

attribute [simp] Test.len_one

variable {E D : Type} [Monoid E] [Monoid D]

section
variable {B C : Ac.{0}} [Abel B] [Measured B] {X Y X' Y' : B}

theorem rk_iso (x : IsoA X X') (y : IsoA Y Y') {f : Mor X Y} {g : Mor X' Y'}
    (h : f ≫ₐ y.hom = x.hom ≫ₐ g) : (len B).rk f = (len B).rk g := by
  rw [← (len B).rk_seq_monic f y.hom_monic, h, (len B).rk_epic_seq x.hom_epic]

theorem rk_map_iso (F : AF C B) {X Y X' Y' : C}
    (x : IsoA X X') (y : IsoA Y Y') {f : Mor X Y} {g : Mor X' Y'}
    (h : f ≫ₐ y.hom = x.hom ≫ₐ g) :
    (len B).rk (F.map f) = (len B).rk (F.map g) :=
  rk_iso (F.iso x) (F.iso y) (by
    change _ ≫ₐ F.map y.hom = F.map x.hom ≫ₐ _
    rw [← F.map_seq, ← F.map_seq, h])

namespace Env

variable (T : Env E B)

def mass := len B T.obj

theorem mass_nonneg : 0 ≤ T.mass := (len B).nonneg _

@[simp] theorem mass_pull (u : D →* E) : (T.pull u).mass = T.mass := rfl

@[simp] theorem mass_plus (R : Env E B) : (T.plus R).mass = T.mass + R.mass :=
  (len B).bip _ _

variable [Tensor B] [TensorMeasured B]

@[simp] theorem mass_left (X : B) : (T.left X).mass = len B X * T.mass :=
  len_tObj _ _

@[simp] theorem mass_right (X : B) : (T.right X).mass = T.mass * len B X :=
  len_tObj _ _

end Env
end

variable {A : Ac.{0}} [Abel A] [Measured A] {X Y Z X' Y' : A}

@[instance_reducible] def Test.push (t : Test E A) (u : E →* D) : Test D A :=
  ⟨t.obj, t.len_one, Alg.push u t.f⟩

@[simp] theorem Test.f_push (t : Test E A) (u : E →* D) :
    (t.push u).f = Alg.push u t.f := rfl

variable [Tensor A] (W : World A) (T : Env E W.B)

namespace Env

open CategoryTheory.Langlands

def rk (f : Arr E X Y) := (len W.B).rk (T.eval W.j f)

theorem len_eval (X : A) : len W.B (T.obj ⊗ₒ W.j X) = T.mass * len A X := by
  rw [len_tObj, W.scales.len_eq]; rfl

theorem rk_nonneg (f : Arr E X Y) : 0 ≤ T.rk W f := (len W.B).rk_nonneg _

@[simp] theorem rk_aid (X : A) : T.rk W (aid (Alg.obj E X)) = T.mass * len A X := by
  rw [rk, eval_aid, Length.rk_aid, len_eval]

theorem rk_le (f : Arr E X Y) : T.rk W f ≤ T.mass * len A X :=
  ((len W.B).rk_le_src _).trans_eq (T.len_eval W X)

theorem rk_test_le (t : Test E A) : T.rk W t.f ≤ T.mass :=
  (T.rk_le W t.f).trans_eq (by simp)

theorem rk_push (u : D →* E) (f : Arr D X Y) :
    T.rk W (push u f) = (T.pull u).rk W f := by
  rw [rk, eval_push]
  rfl

theorem rk_sq (x : IsoA (Alg.obj E X) (Alg.obj E X')) (y : IsoA (Alg.obj E Y) (Alg.obj E Y'))
    {f : Arr E X Y} {g : Arr E X' Y'} (h : f ≫ₐ y.hom = x.hom ≫ₐ g) :
    T.rk W f = T.rk W g :=
  rk_map_iso (T.evalAF W.j) x y h

theorem rk_atom (e : E) (a : Mor X Y) :
    T.rk W (atom e a) = (len W.B).rk (T.act e) * (len A).rk a := by
  rw [rk, eval_atom, rk_tensor_map, W.scales.rk_eq]

theorem rk_coeff (a : Mor X Y) : T.rk W (atom 1 a) = T.mass * (len A).rk a := by
  rw [rk_atom, one, Length.rk_aid]; rfl

theorem rk_pair_coeff (f : Arr E X X') (g : Mor Y Y') :
    T.rk W (pair f (atom 1 g)) = T.rk W f * (len A).rk g := by
  unfold rk
  rw [← rk_iso _ _ (T.move_nat W.j f g), rk_tensor_map, W.scales.rk_eq]

theorem rk_pair_aid (f : Arr E X X') (Y : A) :
    T.rk W (pair f (aid (Alg.obj E Y))) = T.rk W f * len A Y := by
  rw [Alg.aid_eq, rk_pair_coeff, Length.rk_aid]

theorem rk_inter {R : Env E W.B} (e : IsoA T.obj R.obj) (he : T.Inter R e.hom)
    (f : Arr E X Y) : T.rk W f = R.rk W f :=
  rk_iso ((tRight (W.j X)).iso e) ((tRight (W.j Y)).iso e) (he.eval W.j f)

theorem rk_left (P : W.B) (f : Arr E X Y) :
    (T.left P).rk W f = len W.B P * T.rk W f := by
  unfold rk
  rw [rk_iso _ _ (T.eval_left W.j P f), rk_tensor_map, Length.rk_aid]

theorem rk_right (P : W.B) (f : Arr E X Y) :
    (T.right P).rk W f = T.rk W f * len W.B P := by
  rw [← rk_inter W _ _ (T.inter_braid P), rk_left, mul_comm]

theorem rk_seq_le_left (f : Arr E X Y) (g : Arr E Y Z) :
    T.rk W (f ≫ₐ g) ≤ T.rk W f := by
  rw [rk, eval_seq]; exact Length.rk_seq_le_left ..

theorem rk_seq_le_right (f : Arr E X Y) (g : Arr E Y Z) :
    T.rk W (f ≫ₐ g) ≤ T.rk W g := by
  rw [rk, eval_seq]; exact Length.rk_seq_le_right ..

open bip in
theorem rk_plus (R : Env E W.B) (f : Arr E X Y) :
    (T.plus R).rk W f = T.rk W f + R.rk W f := by
  unfold rk
  rw [← Length.rk_map]
  apply rk_iso ((tRight (W.j X)).bipIso _ _) ((tRight (W.j Y)).bipIso _ _)
  apply ext_in
  · have h : (T.plus R).Inter T fst := fun e => map_fst _ _
    simp
    exact h.eval W.j f
  · have h : (T.plus R).Inter R snd := fun e => map_snd _ _
    simp
    exact h.eval W.j f

end Env

variable [TensorMeasured A] [AllLengths A]

theorem exists_test_of_end (f : Arr E X X) (h : 0 < len A X) :
    ∃ t : Test E A, ∀ (W : World A) (T : Env E W.B), T.rk W f = T.rk W t.f * len A X := by
  obtain ⟨P,hP⟩ := AllLengths.exists_len (C := A) (len A X)⁻¹ (inv_nonneg.mpr h.le)
  refine ⟨⟨X ⊗ₒ P, by rw [len_tObj, hP, mul_inv_cancel₀ h.ne'], pair f (aid _)⟩, ?_⟩
  intro W T
  dsimp only
  rw [Env.rk_pair_aid, hP, mul_assoc, inv_mul_cancel₀ h.ne', mul_one]

open bip in
theorem exists_test (f : Arr E X Y) :
    ∃ (t : Test E A) (c : ℝ),
      ∀ (W : World A) (T : Env E W.B), T.rk W f = T.rk W t.f * c := by
  let P := bip X (bip Y (tUnit A))
  have h : 0 < len A P := by
    unfold P; rw [Length.bip, Length.bip, len_tUnit]
    exact add_pos_of_nonneg_of_pos ((len A).nonneg _)
      (add_pos_of_nonneg_of_pos ((len A).nonneg _) zero_lt_one)
  let a : Arr E P X := atom 1 fst
  let b : Arr E Y P := atom 1 (inl ≫ₐ inr)
  let g : Arr E P P := a ≫ₐ f ≫ₐ b
  obtain ⟨t,ht⟩ := exists_test_of_end g h
  let c : Arr E X P := atom 1 inl
  let d : Arr E P Y := atom 1 (snd ≫ₐ fst)
  have he : c ≫ₐ g ≫ₐ d = f := by
    have h₁ : c ≫ₐ a = aid _ := by simp [c, a, P, aid_eq]
    have h₂ : b ≫ₐ d = aid _ := by simp [b, d, P, aid_eq]
    rw [show g = a ≫ₐ f ≫ₐ b from rfl, Mor.seq_assoc, Mor.seq_assoc,
      h₂, Mor.seq_aid, ← Mor.seq_assoc, h₁, Mor.aid_seq]
  refine ⟨t, len A P, fun W T => Eq.trans ?_ (ht W T)⟩
  apply le_antisymm
  · rw [← he]; exact (T.rk_seq_le_right W _ _).trans (T.rk_seq_le_left W _ _)
  · exact (T.rk_seq_le_right W _ _).trans (T.rk_seq_le_left W _ _)

end OAI.Probability.Langlands.Amal
