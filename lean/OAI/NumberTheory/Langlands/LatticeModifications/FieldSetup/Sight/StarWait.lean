module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Normal

/-!
# Pending scalar powers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight

open Digit Set Coil

def light (v r : ℝ) : ℕ := if r < v then 0 else 1

lemma light_step (r j : ℝ) : Langlands.Step (fun v => light (v+j) r) := by
  refine ⟨_,finite_singleton (r-j),fun x _ y _ h => ?_⟩
  have hh := h (r-j) rfl
  simp only [light,← not_le,← le_sub_iff_add_le,hh]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} (d : S.Dial)

def due (v : ℝ) (i : S.Leg) : ℕ :=
  light v (d.t₂ i) + light v (d.t₃ i) +
    light v (d.extra (.inl i)) * d.power (.inl i)

def waiting (v : ℝ) : ℕ := ∑ i, due d v i

lemma waiting_step (j : ℝ) : Langlands.Step (fun v => waiting d (v+j)) := by
  have h : Langlands.Step (fun v => due d (v+j)) :=
    StepOn.pi (fun i => ((light_step ..).map₂ (light_step ..) (·+·)).map₂
      (light_step ..) (fun x y => x + y * _))
  exact h.map (fun f => ∑ i, f i)

namespace Cut

variable {d} {a : S.QuakeShape} {s : Bool} {p : Nat.Primes} {hi : ℝ}
  (h : Cut a s p d hi)
include h

lemma clear {v} (hv : hi < v) : waiting d v = 0 :=
  Finset.sum_eq_zero fun i _ => by
    simp [due,light,(h.mid i).2.trans_lt hv,(h.end_ i).trans_lt hv,(h.extra i).2.trans_lt hv]

lemma main_eq (u : ℝ) (k : ℤ) (hk : after p shutter u = k) :
    main d (fun _ => (beta p).z) u =
      ft p k ((beta p).z ^ waiting d (u+k*logP p)) := by
  have hs {r : ℝ} (hr : r ∈ Icc shutter hi) :
      single (beta p).z r u = ft p k (beta p).z ^ light (u+k*logP p) r := by
    rw [single,hk,after_slot p u k hk ⟨hr.1,hr.2.trans h.span⟩, light]
    split
    · rw [pow_zero,div_self']
    · rw [load_add_one (normal_tag _),pow_one]; simp
  rw [map_pow,waiting,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [leg,Coil.extra,hs (h.mid i),hs ⟨(h.lo _).trans (h.leg i),h.end_ _⟩,hs (h.extra i),
    due,pow_add,pow_add,pow_mul]

end Cut
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight
