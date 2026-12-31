module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Tempo

/-!
# Size of a speed array
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open Plinth Station
open scoped Classical

abbrev Teeth (S : FieldSetup F) (I : Type u) :=
  I → S.clock.Osc → Finset ℕ

abbrev Code (q : Teeth S I) (i : I) := ∀ j, ↥(q i j)

def digits {q : Teeth S I} {i : I} (c : Code q i) : Index S :=
  fun j => c j

def GoodTeeth (r : Station I l y) (U : UFrame I) (a : Badge) (q : Teeth S I)
    (cost : ℝ) :=
  ∀ j, Tendsto (fun i => (q i j).card / stride r a i j) U.f (𝓝 cost)

namespace GoodTeeth

variable {a : Badge} {q : Teeth S I} {c : ℝ}

lemma size (h : GoodTeeth r U a q c) {β} (hp : ∀ᶠ i in U.f, 0 < β i) :
    Grille.Size U β (rush r β a) q c := by
  intro j
  refine (h j).congr' ?_
  filter_upwards [hp] with i hi
  rw [rush_eq, Pi.smul_apply, smul_eq_mul, mul_comm (β i),
    mul_div_mul_right _ _ hi.ne']

lemma card (h : GoodTeeth r U a q c) :
    Tendsto (fun i => Fintype.card (Code q i) / ∏ j, stride r a i j)
      U.f (𝓝 (c ^ Fintype.card S.clock.Osc)) := by
  simpa [Code, Fintype.card_pi, Finset.prod_div_distrib] using
    tendsto_finsetProd Finset.univ (fun j _ => h j)

def amount (r : Station I l y) (a : Badge) (c : ℝ) (i j) :=
  ⌈c * stride r a i j⌉₊

lemma obtain_good {k} {N : Plinth r.v k} {A} (w : Tempo r U N A a)
    (hc : 0 ≤ c) :
    ∃ q, GoodTeeth r U a q c := by
  refine ⟨fun i j => Finset.range (amount r a c i j), fun j => ?_⟩
  simp only [amount, Finset.card_range]
  have h := (w.stride_top j).inv_tendsto_atTop.const_add c
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall (fun i => (le_div_iff₀ (w.stride_pos ..)).mpr (Nat.le_ceil _))) (.of_forall ?_)
  intro i
  have p := w.stride_pos i j
  rw [div_le_iff₀ p, add_mul, Pi.inv_apply, inv_mul_cancel₀ p.ne']
  exact (Nat.ceil_lt_add_one (mul_nonneg hc p.le)).le

end GoodTeeth

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
