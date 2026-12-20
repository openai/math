module

public import OAI.NumberTheory.RankCircuits.SQ.Sampling.Panel
public import OAI.NumberTheory.RankCircuits.Tally.Arithmetic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Sampling

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Panel
open NSA Growth
variable (p : Panel) (G : Scale)

def steps (G : Scale) : ℕˢ := ★[v := G.v](⌈v^2⌉₊+1)

variable (n : ℕˢ)

@[internal] abbrev Walk := HFin p.d ⟶ᵢ HFin (n+2)

instance : HFinite (p.Walk n) := by standardize; infer_instance
instance : Nonempty (p.Walk n) := by standardize; infer_instance

@[internal] def paint : p.Walk n ⟶ᵢ p.hue :=
  ★(fun e => ∏ i : Fin p.colors.length, (p.colors[i.val] : p.R) ^ (e i).val)

theorem paint_unit (e) : p.unit (p.paint n e) := by
  standardize; dsimp only
  exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun _ _ => (Units.isUnit _).pow _)

@[internal] def single : HFin p.d ⟶ᵢ p.Walk n :=
  ★(fun i j => if j = i then ⟨1,by push_cast; omega⟩ else ⟨0,by push_cast; omega⟩)

theorem paint_single (i) : p.paint n (p.single n i) = p.color i := by
  standardize
  dsimp only
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

theorem march (i : HFin p.d) :
    ∃ f : p.Walk n ⟶ᵢ p.Walk n, Function.Bijective (fun x => f x) ∧
      ∀ e : p.Walk n,
        let x := hval (e i)
        let y := hval (f e i)
        (p.paint n (f e) = p.color i * p.paint n e ∧ y = x+1) ∨
        (y = 0 ∧ x = n + 1) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  standardize
  push_cast
  let f := Equiv.piCongrRight (fun j => if j = i then Equiv.addRight (1 : Fin (n+2)) else .refl _)
  refine ⟨f,f.bijective,fun e => ?_⟩
  have val : (f e i).val = ((e i).val+1) % (n+2) := by
    simp [f,Fin.val_add]
  by_cases last : (e i).val = n+1
  · right; exact ⟨by rw [val,last]; exact Nat.mod_self _, last⟩
  left
  have yes : (f e i).val = (e i).val+1 := by rw [val,Nat.mod_eq_of_lt]; omega
  refine ⟨?_,yes⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), yes,pow_succ']
  rw [mul_assoc]
  congr 2
  refine Finset.prod_congr rfl (fun j h => ?_)
  simp [f,(Finset.mem_erase.mp h).1]

theorem steps_range : G.v^2 ≤ steps G ∧ (steps G : ℝˢ) ≤ G.v^2 + 2 := by
  unfold steps
  standardize
  revert capture; intro v
  push_cast
  have := Nat.le_ceil (v^2)
  have := Nat.ceil_lt_add_one (sq_nonneg v)
  constructor <;> linarith

theorem walk_log (kd : G.Mod p.d) :
    G.Mod (hlog (hcard (p.Walk (steps G)))) := by
  have := G.small_hFin kd
  have : G.Small (HFin (steps G + 2)) := G.small_hFin (by push_cast; trop [steps_range G])
  have l := hlog_card_mod G (HFin (steps G + 2))
  unfold Walk
  rw [log_card_fun,hcard_hFin]
  trop only [l,kd]

theorem walk_test [G.Pocket] (kd : G.Mod p.d) : Testable (p.Walk (steps G)) := by
  have := G.small_hFin kd
  have : G.Small (HFin (steps G + 2)) := G.small_hFin (by push_cast; trop [steps_range G])
  exact G.pocket_fun _ _ (hlog_card_mod _ _)

end Panel

end OAI.NumberTheory.RankCircuits.SQ.Sampling
