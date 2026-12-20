module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Roster
public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Widths

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


namespace Stage

variable [NumberField K] (s : Stage K)

/-- Message components other than tiles. -/
abbrev Other (k : ℕ) :=
  s.alphabet × (Fin s.L → Parcel K k) × (s.pad → Bool)

def Msg (k : ℕ) := s.Map × s.Other k

instance (k : ℕ) : Finite (s.Msg k) := by unfold Msg; infer_instance
instance (k : ℕ) : Nonempty (s.Msg k) := by unfold Msg; infer_instance

/-- Assign non-tile components here. -/
def rootRow (K : Type) [Field K] [NumberField K] : Row K := Classical.ofNonempty

abbrev Cue (k : ℕ) (v : Row K) :=
  ((σ : Arch K) → row σ = v → Fin s.J → Bool) × (rootRow K = v → s.Other k)

def post {k : ℕ} (v : Row K) (m : s.Msg k) : s.Cue k v :=
  (fun σ _ => m.1 σ, fun _ => m.2)

lemma posting (k) : Bijective (fun (m : s.Msg k) v => s.post v m) := by
  let undo (p : ∀ v, s.Cue k v) : s.Msg k :=
    (fun σ => (p _).1 σ rfl, (p _).2 rfl)
  constructor
  · exact LeftInverse.injective (g := undo) (fun _ => rfl)
  intro p
  refine ⟨undo p, ?_⟩
  funext v
  apply Prod.ext
  · funext σ h; subst v; rfl
  · funext h; subst v; rfl

lemma msg_log (k) :
    log (Nat.card (s.Msg k)) =
      dim K * (s.J * log 2) +
      (log s.alphabet.card + (s.L * (dim K * (k * log 2)) + s.pad.card * log 2)) := by
  have pos := Finset.card_pos.mpr s.abundant.1
  simp only [Msg, Map, Other, Nat.card_prod, Nat.card_fun, Parcel.count]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_bool,
    Fintype.card_fin, Embeddings.card]
  push_cast
  rw [log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
  simp [log_pow, dim]

lemma entropy (k : ℕ) (b : Band) :
    dim K * (s.v k - rdLog K / 2 - s.L * exp (-s.g)) - s.m * b.ell ≤
    log (Nat.card (s.Msg k)) -
      ((∑ i ∈ s.bare, ((s.spot i).band b).ell) + s.pad.card * log 2) := by
  have hd := dim_ge (K := K)
  have hd0 : 0 < dim K := by linarith
  have h : s.loss + 4*s.dust ≤ exp (-s.g) := by
    have h₁ : 2 * s.loss ≤ exp (-s.g) := soak (by linarith [s.huge])
    have h₂ : 8 * s.dust ≤ exp (-s.g) := soak (by linarith [s.huge])
    linarith
  have alloc : dim K * s.loss + s.m * (4*s.dust) ≤ dim K * s.L * exp (-s.g) := by
    have high := mul_le_mul_of_nonneg_left h (show 0 ≤ dim K * s.L by positivity)
    rw [mul_add] at high
    have a : dim K ≤ dim K * s.L := le_mul_of_one_le_right hd0.le s.hL
    have b : s.m ≤ dim K * s.L :=
      s.mL.trans (le_mul_of_one_le_left (by positivity) hd)
    have hl : 0 < s.loss := exp_pos _
    have hp := s.dust_pos
    apply le_trans _ high
    exact add_le_add (mul_le_mul_of_nonneg_right a hl.le)
      (mul_le_mul_of_nonneg_right b (by positivity))
  have lb := s.abundant.2
  unfold fine at lb
  rw [s.msg_log, s.bare_cost, v]
  linarith

namespace Msg

variable {s} {k : ℕ}

def digit (m : s.Msg k) (j : s.Call) : ℤ := s.bit m.1 m.2.1 j.2
def parcel (m : s.Msg k) (j : Fin s.L) := m.2.2.1 j
def r (m : s.Msg k) := s.boost m.1 m.2.1

def mark (b : Bool) : 𝓞 K := if b then 1 else 0

open scoped Classical in
def offset (m : s.Msg k) (i : s.Sensor) : 𝓞 K :=
  if h : i ∈ s.pad then mark (m.2.2.2 ⟨i,h⟩) else 0

lemma gap (m : s.Msg k) (i) : m.offset i = 0 ∨ (i ∈ s.pad ∧ m.offset i = 1) := by
  unfold offset mark
  split
  · split <;> simp_all
  · exact Or.inl rfl

lemma bits (m : s.Msg k) (j) : m.digit j = 0 ∨ m.digit j = 1 := s.bits _ _ _

lemma posted {m m' : s.Msg k} {j} (hj : s.thin j = true)
    (eqn : s.post j.1 m = s.post j.1 m') : m.digit j = m'.digit j := by
  apply s.posted j.1 _ ((s.thin_iff _).mp hj).2
  intro σ h
  exact congrArg (fun p => p.1 σ h) eqn

omit [NumberField K] in
lemma mark_inj : Injective (mark (K := K)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [mark]

lemma recover {m m' : s.Msg k} (hr : m.r = m'.r)
    (hp : ∀ j, (m.parcel j).val = (m'.parcel j).val)
    (ho : ∀ i, m.offset i = m'.offset i) : m = m' := by
  obtain ⟨ha,hy⟩ := s.boost_inj hr
  refine Prod.ext ha (Prod.ext hy (Prod.ext ?_ ?_))
  · funext j
    apply Parcel.recover
    change _ ∣ (m.parcel j).val - (m'.parcel j).val
    rw [hp, sub_self]
    exact dvd_zero _
  · funext i
    have he := ho i
    rw [offset, dite_eq_left i.property, offset, dite_eq_left i.property] at he
    exact mark_inj he

end Msg

end Stage

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
