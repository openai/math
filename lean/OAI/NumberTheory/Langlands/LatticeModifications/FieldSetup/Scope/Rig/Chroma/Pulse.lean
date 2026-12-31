module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Bar

/-!
# Rational root displacements and pulse products (interface)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open Finset

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} (c : a.Chroma)

abbrev embed (p : Nat.Primes) := algebraMap (WI p) (WR p)
abbrev cut (p : Nat.Primes) (t : ℝ) := Ideal.Quotient.mk (dep p t)
set_option backward.isDefEq.respectTransparency.types false in
abbrev emit (p : Nat.Primes) (t : ℝ) := (cut p t).comp (embed p)

def ready (p : Nat.Primes) (t : ℝ) (k : ℕ) : Prop :=
  t ≤ (p.val : ℝ) ^ (k+1) * interval p

def overtone : ℕ → (WR p)ˣ
  | 0 => c.β.z
  | n+1 => FF (overtone n)

def pulse (k : ℕ) : (WR p)ˣ :=
  ∏ n ∈ range k, c.overtone (n+1) / pu

def keyUnit (k : ℕ) (d : Bool) : (WR p)ˣ :=
  if d then c.pulse k else pu / c.pulse k

lemma overtone_val (n) :
    (c.overtone n).val = embed p (p.val - c.tone ^ (p.val ^ n)) := by
  induction n with
  | zero => rw [overtone,Tag.z_val,c.βeq,pow_zero,pow_one]; rfl
  | succ n ih =>
    change Frame.frob (c.overtone n).val = _
    rw [ih,embed,Frame.frob_algebraMap,map_sub,map_natCast,map_pow,
      tone,keycap,frob_teichmuller, ← map_pow, ← map_pow,
      pow_succ',pow_mul]

lemma pulse_zero : c.pulse 0 = 1 := by simp [pulse]

lemma pulse_succ (k) :
    c.pulse (k+1) = FF (c.pulse k) * FF (c.β.z / pu) := by
  rw [pulse,prod_range_succ',pulse,map_prod,map_div,FF_pu]
  simp only [map_div,FF_pu]
  rfl

/-- Through depth t, the root displacement `n` appears as
`n * keyUnit ^ w` at block start in D-centered frames. -/
def displacement (k : ℕ) (d : Bool) (n w : ℕ) : WR p :=
  n * (c.keyUnit k d).val ^ w

def Gift : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃k⦄, ready p t k →
    ∀ (d : Bool) (r : Cog S d),
    let i : a.Key := .inl ⟨d,r⟩
    ∀ (n : ℕ) (x v : WI p), x ∈ safe p t →
      cut p t (c.displacement k d n (a.width i)) =
        emit p t (x + c.base i ^ a.width i * v) →
      c.Ghost t i x

lemma ready_eventually (p : Nat.Primes) (t) : ∃ k, ready p t k := by
  have bp : (1:ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (t / interval p) bp
  exact ⟨k,(div_le_iff₀ (interval_pos p)).mp
    (hk.le.trans (pow_le_pow_right₀ bp.le (Nat.le_succ k)))⟩

lemma Gift.pure {c : a.Chroma} (h : c.Gift) {t} (ht : 0 < t) (d : Bool) (r : Cog S d) :
    c.Pure t (.inl ⟨d,r⟩) := by
  obtain ⟨k,hk⟩ := ready_eventually p t
  intro x hx
  exact h ht hk d r 0 _ (-x) (Ideal.mul_mem_left _ _ hx) (by simp [displacement])

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma
