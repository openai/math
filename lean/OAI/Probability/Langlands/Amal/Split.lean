module

public import OAI.Probability.Langlands.Amal.EnvTensor
public import OAI.Probability.Langlands.Amal.Clean
public import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Tensor-separated actions
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac

open Alg

variable {A B : Ac.{0}} [Tensor A] [Tensor B] {E : Type} [Monoid E]

namespace Env

def Carries (T U V : Env E B) (p q : E →* E) (i : IsoA T.obj (U.obj ⊗ₒ V.obj)) : Prop :=
  ∀ x y, T.act (p x * q y) ≫ₐ i.hom = i.hom ≫ₐ U.act x ⊗ₐ V.act y

variable {T U V : Env E B} {p q : E →* E} {X X' Y Y' : A}

theorem carries (i : IsoA T.obj (U.obj ⊗ₒ V.obj))
    (hp : ∀ x, T.act (p x) ≫ₐ i.hom = i.hom ≫ₐ U.act x ▷ₐ V.obj)
    (hq : ∀ y, T.act (q y) ≫ₐ i.hom = i.hom ≫ₐ U.obj ◁ₐ V.act y) :
    T.Carries U V p q i := by
  intro x y
  rw [mul,Mor.seq_assoc,hq,← Mor.seq_assoc,hp,Mor.seq_assoc,tMap_seq_tMap,Mor.aid_seq,Mor.seq_aid]

def carryMove (j : TFun A B) {R S P : B} (i : IsoA P (R ⊗ₒ S)) (X Y : A) :
    IsoA (P ⊗ₒ j (X ⊗ₒ Y)) ((R ⊗ₒ j X) ⊗ₒ (S ⊗ₒ j Y)) :=
  (i.tensor (j.mul _ _).symm).trans (shuttle ..)

theorem Carries.move {i} (h : T.Carries U V p q i) (j : TFun A B)
    (f : Arr E X X') (g : Arr E Y Y') :
    T.eval j (pair (push p f) (push q g)) ≫ₐ (carryMove j i X' Y').hom =
      (carryMove j i X Y).hom ≫ₐ U.eval j f ⊗ₐ V.eval j g := by
  induction f using Alg.ind with
  | add => simp [*, add_pair, Mor.add_seq, Mor.seq_add, add_tMap]
  | atom x a =>
    induction g using Alg.ind with
    | add => simp [-push_atom, *, pair_add, Mor.add_seq, Mor.seq_add, tMap_add]
    | atom y b =>
      have m : j.map (a ⊗ₐ b) ≫ₐ (j.mul ..).inv = (j.mul ..).inv ≫ₐ j.map a ⊗ₐ j.map b := by
        apply (j.mul ..).hom_isIso.cancel_left.mp
        rw [← Mor.seq_assoc, ← j.mul_nat, Mor.seq_assoc, IsoA.hom_inv,Mor.seq_aid,
          ← Mor.seq_assoc,IsoA.hom_inv,Mor.aid_seq]
      simp only [push_atom,pair_atom,eval_atom,carryMove,IsoA.trans_hom,IsoA.tensor_hom,
        IsoA.symm_hom]
      rw [← Mor.seq_assoc,tMap_seq_tMap,h,m,← tMap_seq_tMap,Mor.seq_assoc,
        shuttle_nat,Mor.seq_assoc]

variable [Abel A] [Measured A]

theorem Carries.rk {W : World A} {T U V : Env E W.B} {i} (h : T.Carries U V p q i)
    (f : Arr E X X') (g : Arr E Y Y') :
    T.rk W (pair (push p f) (push q g)) = U.rk W f * V.rk W g := by
  unfold Env.rk
  rw [rk_iso _ _ (h.move W.j f g),rk_tensor_map]

end Env

variable [Abel A] [Measured A]

theorem pure_regular [TensorMeasured A] : Pure (AF.id A) (tensorBi A) := by
  have eqn {X Y Z : A} (V : A) (f : Mor X Z) (g : Mor Y Z) :
      ((tensorBi A).right V).preRange f g =
        (tRight V).sub ((AF.id A).preRange f g) := by
    rw [AF.preRange,AF.preRange,(tRight_exact _).sub_pull,(tRight_exact _).sub_range]
    rfl
  constructor
  · intro X Y Z U V f g h
    rw [eqn]
    let p : Sb X := (AF.id A).preRange f g
    have hp : (tRight U).sub p = (p.incl ▷ₐ U).range := rfl
    change subRead ((tRight U).sub p) (X ◁ₐ h) = _
    rw [subRead_eq,hp,← Mor.range_seq,tMap_seq_tMap,Mor.seq_aid,Mor.aid_seq,← Length.rk,
      rk_tensor_map,Length.rk_incl]
    rfl
  · intro X Y Z U V f g h
    rw [eqn]
    let p : Sb X := (AF.id A).preRange f g
    have hp : (tRight V).sub p = (p.proj ▷ₐ V).ker := (tRight_exact _).sub_eq_ker_proj p
    change quoRead ((tRight V).sub p) (X ◁ₐ h) =
      (len A X - (len A).sb p) * (len A).rk h
    rw [quoRead_eq,hp,← Mor.ker_seq,tMap_seq_tMap,Mor.aid_seq,Mor.seq_aid,
      ← (len A).ker_add_rk (p.proj ⊗ₐ h),add_sub_cancel_left,rk_tensor_map,
      ← (len A).ker_add_rk p.proj,p.ker_proj,add_sub_cancel_left]

omit [Tensor A] in
theorem Pure.change_first {C : Ac.{0}} {F G : AF C A} {H : BiAF C C A}
    (h : Pure F H) (r : ∀ {X Y} (f : Mor X Y), (len A).rk (G.map f) = (len A).rk (F.map f)) :
    Pure G H := by
  constructor
  · intro X Y Z U V f g k
    rw [h.sub,cut_len,cut_len]
    simp only [r]
  · intro X Y Z U V f g k
    have l : len A (G X) = len A (F X) := by simpa using r (aid X)
    rw [h.quo,l,cut_len,cut_len]
    simp only [r]

open Slots

theorem Env.Carries.clean {Λ κ : Type} {W : World A}
    {T U : Env (Slots Λ κ) W.B} {i} (h : T.Carries U U ev od i) (hu : U.mass = 1)
    (ht : T.mass = 1) :
    T.Clean W := by
  have like : (T.pull ev).Like (U.right U.obj) := by
    refine ⟨i,fun x => ?_⟩
    simpa using h x 1
  have hp : Pure (U.evalAF W.j) (T.weave W) :=
    pure_regular.via (U.evalAF W.j)
      { app := fun _ => .refl _
        natural := fun f => (Mor.seq_aid _).trans (Mor.aid_seq _).symm }
      { app := fun _ _ => Env.carryMove W.j i _ _
        natural := fun f g => h.move W.j f g }
  refine ⟨ht,hp.change_first ?_⟩
  intro X Y f
  change T.rk W f = U.rk W f
  erw [← Env.rk_ev, Env.rk_push, like.rk, Env.rk_right,
    show len W.B U.obj = 1 from hu,mul_one]

end OAI.Probability.Langlands.Amal
