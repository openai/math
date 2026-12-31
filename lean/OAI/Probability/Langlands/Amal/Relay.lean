module

public import OAI.Probability.Langlands.Amal.Test
public import OAI.Probability.Langlands.Amal.Ports
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Routing coefficients along ports
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac

open Alg
variable {A : Ac.{0}} [Tensor A] {X Y Z : A} {E : Type} [Monoid E]

def relay (p : Port X Y) : Arr E X X →+ Arr E Y Y :=
  Alg.lift (fun e a => atom e (send p a)) (by simp [send_add,atom_add])

@[simp] theorem relay_atom (p : Port X Y) (e : E) (a) :
    relay p (atom e a) = atom e (send p a) := lift_atom ..

theorem relay_seq (p : Port X Y) (f g : Arr E X X) :
    relay p (f ≫ₐ g) = relay p f ≫ₐ relay p g := by
  induction f using Alg.ind with
  | add => simp only [map_add,Mor.add_seq, *]
  | atom =>
    induction g using Alg.ind with
    | add => simp only [map_add,Mor.seq_add, *]
    | atom => simp [send_seq]

theorem relay_refl (f : Arr E X X) : relay (.refl X) f = f := by
  induction f using Alg.ind <;> simp [*]

theorem relay_trans (p : Port X Y) (q : Port Y Z) (f : Arr E X X) :
    relay (p.trans q) f = relay q (relay p f) := by
  induction f using Alg.ind <;> simp [send_trans, *]

variable [Abel A] [Measured A] [TensorMeasured A]

theorem Env.rk_relay (W : World A) (T : Env E W.B) (hx : len A X = 1)
    (hy : len A Y = 1) (p : Port X Y) (f : Arr E X X) :
    T.rk W (relay p f) = T.rk W f := by
  cases p; rename_i P i
  have hl := (len A).iso i
  rw [len_tObj,hx,hy,one_mul] at hl
  have e := T.rk_pair_aid W f P
  rw [hl,mul_one] at e
  rw [← e]
  symm
  apply T.rk_sq W ((coeff E A).iso i) ((coeff E A).iso i)
  change _ ≫ₐ atom 1 i.hom = atom 1 i.hom ≫ₐ _
  clear e
  induction f using Alg.ind with
  | add => simp only [add_pair,map_add,Mor.add_seq,Mor.seq_add, *]
  | atom => rw [Alg.aid_eq,pair_atom,relay_atom,atom_seq,atom_seq,mul_one,mul_one,one_mul,eq_send]

theorem send_scale (hx : len A X = 1) (p : Port X Y) (a) :
    (len A).rk (send p a) = len A Y * (len A).rk a := by
  cases p; rename_i P i
  rw [← (len A).iso i,len_tObj,hx,one_mul,← rk_iso i i (eq_send ..),
    rk_tensor_map,Length.rk_aid,mul_comm]

end OAI.Probability.Langlands.Amal
