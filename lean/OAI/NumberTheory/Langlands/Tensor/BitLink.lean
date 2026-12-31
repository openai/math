module

public import OAI.NumberTheory.Langlands.Tensor.Diag
public import OAI.NumberTheory.Langlands.Tensor.Test.Relabel
public import OAI.NumberTheory.Langlands.Tensor.Restricts
import OAI.NumberTheory.Langlands.Tensor.Format.Map
import OAI.NumberTheory.Langlands.Tensor.Box
import OAI.NumberTheory.Langlands.Tensor.Blocks
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product

/-! # A binary link between any two sites -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Test

variable {X Y K : Type} [Field K] {τ : Tariff K}

open Classical in
def bitLink (x y : X) : Test X K :=
  mk (.diag {x,y} (by simp)) (fun _ : Bool => 1)

theorem bitLink_comm (x y : X) : bitLink (K := K) x y = bitLink y x := by
  classical
  simp only [bitLink, Finset.pair_comm x y]

theorem relabel_bitLink (f : X → Y) (x y : X) :
    relabel (K := K) f (bitLink x y) = bitLink (f x) (f y) := by
  classical
  simp [bitLink, relabel_mk, Format.map_diag]

theorem Restricts.from_bitLink (x y : X) :
    Restricts τ (bitLink x y) 1 := by
  classical
  let f : Unit ↪ Bool := ⟨fun _ => true, fun _ _ _ => rfl⟩
  let D : Format X Bool := .diag {x,y} (by simp)
  have h : D.IsBox (Set.range f) := by
    rw [show Set.range f = {true} from Set.range_const]
    exact .singleton _
  rw [one_def, Subsingleton.elim Format.triv (D.pull f)]
  exact box_pull f h (fun _ => 1)

theorem Restricts.to_loop (hna : τ.side = 0) (x : X) :
    Restricts τ 1 (bitLink x x) := by
  classical
  let M : Matrix Bool Unit K := .of fun _ _ => 1
  have hm : τ.op M ≤ 0 := (τ.op_nonarch_le hna).mpr fun _ _ => τ.charge_one.le
  let C : Format X Unit := .triv
  let t : Unit × Unit → K := fun _ => 1
  have a : 1 = mk ((Format.single x).prod C) t := by
    rw [one_def]
    exact mk_equiv (Equiv.prodPUnit Unit).symm (by simp [C]) (fun _ => rfl)
  have b : mk ((Format.single x).prod C) (act M t) = bitLink x x := by
    refine mk_equiv (Equiv.prodPUnit Bool) (by simp [C]) ?_
    simp [act,M,t,finsum_eq_sum_of_fintype]
  rw [a, ← b]
  exact step x C t M hm

end OAI.NumberTheory.Langlands.Tensor.Test

namespace OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw

variable {X K : Type} [Field K] {τ} {p : Price X K} (hp : p.WeakLaw τ)

include hp

theorem bitLink_eq (x y : X) :
    p (Test.bitLink x y) = ↑((p.gap τ x y + τ.side) * Real.log 2) :=
  hp.diag_bit ..

theorem bitLink_pow (hna : τ.side = 0) (x y : X) (n : ℕ) :
    p (Test.bitLink x y ^ n) = ↑(n * p.gap τ x y * Real.log 2) := by
  rw [hp.pow, hp.bitLink_eq, hna, add_zero, mul_assoc,
    ← WithBot.coe_natCast, ← WithBot.coe_mul]

end OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw
