module
public import OAI.NumberTheory.RankCircuits.Place.API
public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA

/-- Pick one of the embeddings giving a given absolute value. -/
def focusEmb {K : Type} [Field K] {p : Nat.Primes} (v : FinEmb K p) :
    FinEmb K p := Classical.epsilon (h := ⟨v⟩) (fun w => ∀ x, ‖w x‖ = ‖v x‖)

section
variable {K : Type} [Field K] {p : Nat.Primes}

lemma focusEmb_norm (v : FinEmb K p) :
    ∀ x, ‖focusEmb v x‖ = ‖v x‖ :=
  Classical.epsilon_spec (p := fun w : FinEmb K p => ∀ x, ‖w x‖ = ‖v x‖)
    ⟨v,fun _ => rfl⟩

lemma focusEmb_eq {v w : FinEmb K p} (h : ∀ x, ‖v x‖ = ‖w x‖) :
    focusEmb v = focusEmb w := by
  simp [focusEmb,h]

structure Focus (K : Type) [Field K] where
  p : Nat.Primes
  emb : FinEmb K p
  focused : focusEmb emb = emb

namespace Focus

def here (v : FinEmb K p) : Focus K :=
  ⟨p, focusEmb v, focusEmb_eq (focusEmb_norm v)⟩

lemma here_eq {v w : FinEmb K p} (h : ∀ x, ‖v x‖ = ‖w x‖) :
    here v = here w := by simp [here,focusEmb_eq h]

variable [NumberField K]

def see (v : FinEmb K p) (σ : Gal(K/ℚ)) : Focus K :=
  here (v.comp σ.toRingEquiv.toRingHom)

def frob (i : Focus K) : Gal(K/ℚ) := frobeniusAt i.emb

variable [PlaceAPI] [IsGalois ℚ K]

lemma as_high (h : Unram K p) (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    frobeniusAt v * σ = σ * (see v σ).frob := by
  symm
  rw [←eq_inv_mul_iff_mul_eq]
  symm
  unfold frob see here
  apply PlaceAPI.eq_frobeniusAt h
  intro x hx
  rw [←map_pow,←map_sub]
  simp only [focusEmb_norm] at hx ⊢
  simpa using PlaceAPI.frobeniusAt_spec v (σ x) hx

lemma see_high (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    see v (frobeniusAt v * σ) = see v σ :=
  here_eq (fun x => PlaceAPI.frobeniusAt_norm v (σ x))

end Focus
end

namespace NF
variable (k : NF)

/-- Index of an adaptive-at-each-place datum. -/
@[internal] def irises : Obj := ★(Focus k.K)
abbrev Iris := k.irises.El

@[internal] def here {p : HPri} (v : k.fin p) : k.Iris := ★(Focus.here v)
@[internal] def see {p : HPri} (v : k.fin p) (σ : k.Gal) : k.Iris := ★(Focus.see v σ)

variable {k}

@[internal] def Iris.p (i : k.Iris) : HPrime := ★(i.p)
@[internal] def Iris.emb (i : k.Iris) : k.fin i.p := ★(i.emb)
@[internal] def Iris.abs (i : k.Iris) (x : k.K) : ℝˢ := ★(‖i.emb x‖)
@[internal] def Iris.frob (i : k.Iris) : k.Gal := ★(i.frob)

@[simp] theorem here_p {p : HPri} (v : k.fin p) : (k.here v).p = p := by standardize; rfl

@[simp] theorem see_p {p : HPri} (v : k.fin p) (σ) :
    (k.see v σ).p = p := by standardize; rfl

theorem see_abs {p : HPri} (v : k.fin p) (σ) (x : k.K) :
    (k.see v σ).abs x = ★(‖v (σ x)‖) := by
  standardize; exact focusEmb_norm _ _

@[simp] theorem see_high [PlaceAPI] {p : HPri} (v : k.fin p) (σ) :
    k.see v (k.asHigh v 1 σ) = k.see v σ := by
  standardize; rw [pow_one]; exact Focus.see_high ..

theorem asHigh_eq [PlaceAPI] {p : HPri} (v : k.fin p) (σ)
    (h : ★(Unram k.K p)) :
    k.asHigh v 1 σ = ★[π := (k.see v σ).frob](σ * π) := by
  standardize with h; rw [pow_one]; exact Focus.as_high h ..

end NF
end OAI.NumberTheory.RankCircuits.Square
