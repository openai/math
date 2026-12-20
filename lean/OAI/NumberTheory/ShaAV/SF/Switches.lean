module

public import OAI.NumberTheory.ShaAV.SF.Jets.Arena
public import OAI.NumberTheory.ShaFiniteness.Op.VPlace

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
variable {B : ArenaV u K} {M : Type}

namespace SwitchV

variable {T T' : Type*}

structure Realizes (S : SwitchV B M) (ev : Finset (FinEmb K B.p))
    (sh : FinEmb K B.p → M → u.Γ) (a : VPlace K B.p → M → T) : Prop where
  mass : (Nat.card (FinEmb K B.p) : ℝ) ≤ ev.card * (2 * u.P / u.X ^ 60)
  branches (w) : w ∈ ev → ∃ A : Finset Gal(K/ℚ),
    (1 - 1 / u.X) * (Nat.card Gal(K/ℚ) : ℝ) ≤ A.card ∧
    ∀ σ ∈ A, S.CanShift w σ (a (VPlace.mk (w.comp σ))) (sh w)

theorem Realizes.mono {S : SwitchV B M} {ev sh a} (h : S.Realizes ev sh (T := T) a)
    {a' : VPlace K B.p → M → T'} (f : VPlace K B.p → T' → T)
    (hf : ∀ v m, f v (a' v m) = a v m) : S.Realizes ev sh a' where
  mass := h.mass
  branches w hw := by
    obtain ⟨A, hA, h'⟩ := h.branches w hw
    refine ⟨A, hA, fun σ hσ ha => ?_⟩
    obtain ⟨t, ht, χ, hχ⟩ := h' σ hσ ha
    refine ⟨t, ht, χ ∘ f (VPlace.mk (w.comp σ)), fun m => ?_⟩
    rw [Function.comp_apply, hf, hχ]

end SwitchV

namespace ArenaV

/-- Offsets in this common arithmetic arena. -/
abbrev Offsets (B : ArenaV u K) := VPlace K B.p → Fin u.d → u.Γ

/-- The event-dependent target of the switch. -/
def target (B : ArenaV u K) (q : B.Offsets) (x : M → u.Box) (b : M → Fin u.r) (τ : u.Γ)
    (ℓ : Bool) (w : FinEmb K B.p) (m : M) : u.Γ :=
  horizV (q (VPlace.mk w)) (x m) + (if ℓ then (b m : ℕ) • τ else 0)

/-- Simultaneous availability of all switches. -/
def Prepared (B : ArenaV u K) (q : B.Offsets) : Prop :=
  ∀ e, IsEdgeV e →
    ∀ (τ : u.Γ) (M : Type) (x : M → u.Box) (z : M → u.Γ) (b : M → Fin u.r),
    ∃ S : SwitchV B M, ∀ ℓ : Bool, ∃ ev,
      S.Realizes ev (B.target q x b τ ℓ) (fun v m => tagV (q v) e (x m) (z m) (b m))

end ArenaV

end OAI.NumberTheory.ShaFiniteness
