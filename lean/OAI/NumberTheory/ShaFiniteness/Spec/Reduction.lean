module

public import OAI.NumberTheory.ShaFiniteness.Green.Base
public import OAI.NumberTheory.ShaFiniteness.Pad.Defs
public import OAI.NumberTheory.RankCircuits.EC.Disk
import OAI.NumberTheory.ShaFiniteness.Green.Local
import OAI.NumberTheory.ShaFiniteness.Twist.Fixer
import OAI.NumberTheory.RankCircuits.EC.Parameter

/-!
# Reduction subgroup
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable (E : Geo) {p : Nat.Primes} (e : Pad p)

def near : AddSubgroup Pt where
  carrier := {P | E.rho (.fin e) P < 1}
  zero_mem' := show E.rho _ _ < _ by simp
  add_mem' hx hy := (E.rho_ultra ..).trans_lt (max_lt hx hy)
  neg_mem' := fun {x} hx => show E.rho _ _ < _ from (E.rho_neg _ x).trans_lt hx

def red : Pt →+ Pt ⧸ near E e := QuotientAddGroup.mk' _

lemma red_eq_zero (x) : red E e x = 0 ↔ E.rho (.fin e) x < 1 :=
  QuotientAddGroup.eq_zero_iff _

lemma red_eq (x y) : red E e x = red E e y ↔ E.rho (.fin e) (x-y) < 1 := by
  rw [← red_eq_zero, map_sub, sub_eq_zero]

lemma red_order {x} {n : ℕ} (hn : ¬ p.val ∣ n) (hx : x ∈ grid n) :
    addOrderOf (red E e x) = addOrderOf x := by
  rw [addOrderOf_eq_addOrderOf_iff]
  intro k
  rw [← map_nsmul]
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  by_contra ne
  exact ((red_eq_zero ..).mp h).ne
    (E.rho_grid_unit _ ((World.v_nat_unit ..).mpr hn) ((grid n).nsmul_mem hx k) ne)

lemma red_bound (p : Nat.Primes) {x} (hx : x ∈ Algebraic E) :
    ∃ B, ∀ e : Pad p, addOrderOf (red E e x) ≤ B := by
  obtain ⟨K,_,hK⟩ := exists_defined hx
  choose lift hlift using padRes_surjective K p
  obtain ⟨B,hB⟩ := Finite.exists_le (fun v => addOrderOf (red E (lift v) x))
  refine ⟨B,fun e => le_of_eq_of_le ?_ (hB (padRes K e))⟩
  rw [addOrderOf_eq_addOrderOf_iff]
  intro k
  rw [← map_nsmul, ← map_nsmul, red_eq_zero, red_eq_zero]
  have h := congrArg (fun v : FinEmb K p => (Place.fin ⟨p,v⟩)) (hlift (padRes K e)).symm
  exact iff_of_eq (congrArg (· < 1) (over_rho ((Defined E K).nsmul_mem hK k)
    (w := .fin e) (w' := .fin _) h))

lemma red_all (S : Finset Nat.Primes) (Z : Set Pt) (hf : Z.Finite)
    (hz : ∀ z ∈ Z, z ∈ Algebraic E) :
    ∃ B, ∀ q ∈ S, ∀ (d : Pad q), ∀ z ∈ Z, addOrderOf (red E d z) ≤ B := by
  have := hf.to_subtype
  choose b hb using fun i : S × Z => red_bound E i.1 (hz i.2 i.2.property)
  obtain ⟨B,hB⟩ := Finite.exists_le b
  exact ⟨B, fun q hq d z h => (hb (⟨q,hq⟩,⟨z,h⟩) d).trans (hB _)⟩

end OAI.NumberTheory.ShaFiniteness.Spec
