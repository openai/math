module
public import OAI.NumberTheory.RankCircuits.LT.Arch.Hall
public import OAI.NumberTheory.RankCircuits.LT.Finite.Sphere
public import OAI.NumberTheory.RankCircuits.LT.Holo.Ade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

abbrev Tones (K : Type) [Field K] [NumberField K] :=
  ∀ p : Primes, Spot K (some p) → ℂ

/-- Automorphic eigenfunction **without** any level condition away from S.
Only continuous and bounded, with center, arch type, and good Hecke conditions.
No normalization (zero allowed). -/
structure Singer (S : Set Primes) (ω : (Ade K)ˣ →* ℂ) (t : Tones K)
    (f : GL2 (Ade K) → ℂ) : Prop where
  continuous : Continuous f
  bounded : ∃ C, ∀ x, ‖f x‖ ≤ C
  rational (g : GL2 K) (x) : f (map Ade.diag g * x) = f x
  center (z x) : f (x * scalar z) = ω z * f x
  knob (v : Spot K none) (h : Knob) : (h.ade v).act f = f
  sph (p : Primes) (hp : p ∈ S) (v : Spot K (some p)) : v.eK.act f = f
  tone (p : Primes) (hp : p ∈ S) (v : Spot K (some p)) : v.T.act f = t p v • f
  cusp : Cuspidal f

def Occurs (S : Set Primes) (ω : (Ade K)ˣ →* ℂ) (t : Tones K) : Prop :=
  ∃ f, Singer S ω t f ∧ f ≠ 0

def Attuned (S : Set Primes) (ω : (Ade K)ˣ →* ℂ) (t : Tones K)
    (W : Amp (GL2 (Ade K))) : Prop :=
  ∃ f, Singer S ω t f ∧ f ≠ 0 ∧ W.act f = f

variable {S S' : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t t' : Tones K}

lemma Attuned.occurs {W} (h : Attuned S ω t W) : Occurs S ω t := by
  obtain ⟨f, hf, n, _⟩ := h
  exact ⟨f, hf, n⟩

lemma Occurs.recut (h : Occurs S ω t) (sub : S' ⊆ S)
    (eq : ∀ p ∈ S', ∀ v, t p v = t' p v) :
    Occurs S' ω t' := by
  obtain ⟨f, hf, n⟩ := h
  exact ⟨f, {hf with
    sph := fun p hp => hf.sph p (sub hp)
    tone := fun p hp v => by rw [hf.tone p (sub hp), eq p hp]
    }, n⟩

lemma Occurs.continuous (h : Occurs S ω t) : Continuous ω := by
  obtain ⟨f, hf, n⟩ := h
  obtain ⟨x, hx⟩ := Function.ne_iff.mp n
  have : Continuous (fun z => f (x * scalar z) / f x) :=
    (hf.continuous.comp (by fun_prop)).div_const _
  exact this.congr (fun z => by rw [hf.center, mul_div_cancel_right₀ _ hx])

lemma Occurs.principal (h : Occurs S ω t) (a : Kˣ) : ω (Ade.diagU a) = 1 := by
  obtain ⟨f, hf, n⟩ := h
  obtain ⟨x, hx⟩ := Function.ne_iff.mp n
  apply mul_right_cancel₀ hx
  rw [one_mul, ← hf.center, (scalar_commute x _).eq.symm]
  simpa only [map_scalar] using! hf.rational (scalar a) x

lemma Occurs.unit (h : Occurs S ω t) (p : Primes) (hp : p ∈ S)
    (v : Spot K (some p)) (z : v.Fˣ) (hz : ‖z.val‖ = 1) :
    ω (v.place.postU z) = 1 := by
  obtain ⟨f, hf, n⟩ := h
  obtain ⟨x, hx⟩ := Function.ne_iff.mp n
  apply mul_right_cancel₀ hx
  rw [one_mul, ← hf.center, ← Place.postG_scalar]
  exact (v.eK_act_fixed hf.continuous).mp (hf.sph p hp v) x _ (Spot.scalar_mem_ballG.mpr hz)
