module

public import OAI.Probability.Langlands.Amal.GradeFilter
public import OAI.NumberTheory.Langlands.CouplingAttainment
public import OAI.NumberTheory.Langlands.TFun.Coeff
import OAI.Probability.Langlands.Amal.IIDBuild
import OAI.CategoryTheory.Langlands.FreeAc.FreeCountable
import OAI.NumberTheory.Langlands.Law.Closed
import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Realizing the replica row
-/



noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

variable {E : Type} [Monoid E] {A B C : Ac.{0}}

namespace Env

open CategoryTheory.Langlands.FreeAc

abbrev signature (E : Type) : Signature Unit := fun _ _ => E

def rep (T : Env E A) : Rep (signature E) A where
  obj _ := T.obj
  map {x y} e := match x,y,e with
    | .leaf _, .leaf _, e => T.act e
    | _, _, _ => 0

theorem present [Countable E] (T : Env E A) :
    ∃ (C : Ac.{0}) (_ : Countable C) (_ : ∀ X Y : C, Countable (Mor X Y))
      (R : Env E C) (F : AF C A), R.thru F = T := by
  let v : Word Unit := .leaf ()
  let eqs : Equations (signature E) := fun _ _ f g => T.rep.eval f = T.rep.eval g
  let t (e : E) : Term (signature E) v v := .gen e
  let R : Env E (cat eqs) := {
    obj := leaf eqs ()
    act e := realize eqs (t e)
    one := realize_eq eqs (g := Term.id v) T.one
    mul x y := realize_eq eqs (g := .seq (t x) (t y)) (T.mul x y) }
  have h : T.rep.Valid eqs := fun _ _ g => g
  exact ⟨_,inferInstance,fun _ _ => inferInstance,R,T.rep.lift h,rfl⟩

end Env

open Alg

theorem expand {X Y : A} (f : Arr E X Y) :
    ∃ (n : ℕ) (e : Fin n → E) (a : Fin n → Mor X Y), f = ∑ i, atom (e i) (a i) := by
  suffices ∃ (ι : Type) (_ : Fintype ι) (e : ι → E) (a : ι → Mor X Y),
      f = ∑ i, atom (e i) (a i) from by
    obtain ⟨ι,H,e,a,rfl⟩ := this
    let p := (Fintype.equivFin ι).symm
    exact ⟨_,e ∘ p,a ∘ p,(p.sum_comp (fun i => atom (e i) (a i))).symm⟩
  induction f using Alg.ind with
  | atom e a => exact ⟨Unit,inferInstance,fun _ => e,fun _ => a,by simp⟩
  | add _ _ h k =>
    obtain ⟨ι,H,e,a,rfl⟩ := h
    obtain ⟨κ,I,d,b,rfl⟩ := k
    exact ⟨ι ⊕ κ,inferInstance,Sum.elim e d,Sum.elim a b,by rw [Fintype.sum_sum_type]; rfl⟩

variable [Abel A] [Measured A] [Tensor A]

set_option backward.isDefEq.respectTransparency.types false in
theorem rank_test (W : World A) (R : Env E C) (F : AF C W.B)
    {X Y : A} {n : ℕ} (e : Fin n → E) (a : Fin n → Mor X Y) :
    (R.thru F).rk W (∑ i, atom (e i) (a i)) =
      Law.observe F W.j.toAF ⟨n,⟨R.obj,R.obj,R.act ∘ e⟩,⟨X,Y,a⟩⟩ := by
  rw [Env.rk,Env.eval,AF.map_sum]
  simp only [Env.evalAF_map,Env.eval_atom]; rfl

variable [TensorMeasured A]

theorem replica [Countable E] (W : World A) (T : Env E W.B)
    (h : W.j.External) (g : Law.Attains A) :
    ∃ U : Env E A, ∀ {X Y : A} (f : Arr E X Y), U.rk (.self A) f = T.rk W f := by
  obtain ⟨C,c,d,R,F,rfl⟩ := T.present
  have t : Law.Realizable (Law.observe F W.j.toAF) := Law.Realizable.pull h F
  obtain ⟨G,t⟩ := g.realize t
  refine ⟨R.thru G,fun f => ?_⟩
  obtain ⟨n,e,a,rfl⟩ := expand f
  rw [rank_test,rank_test,← t]; rfl

public theorem marked {Λ : Type} [Countable Λ]
    (W : World A) (h : W.j.External) (g : Law.Attains A)
    (ha : BatterySequences A) (hb : BatterySequences W.B)
    (x : Tuple Λ W.B) (hx : len W.B x.obj = 1) :
    ∃ s : Stock Λ W, s.Marks x := by
  obtain ⟨T,ht,⟨split⟩,p⟩ := exists_pin hb x hx
  obtain ⟨U,k⟩ := replica W T h g
  have hu := k (aid (obj _ (tUnit A)))
  rw [Env.rk_aid,Env.rk_aid,len_tUnit,ht,mul_one,mul_one] at hu
  obtain ⟨V,v⟩ := Env.exists_iid ha U hu
  exact ⟨⟨T,split,ht,U,k,V,v⟩,hx,p⟩

end OAI.Probability.Langlands.Amal
