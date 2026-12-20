module

public import OAI.NumberTheory.ShaFiniteness.Jets.Arena
public import OAI.NumberTheory.ShaFiniteness.Op.VPlace

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
variable {B : Arena E u K} {M : Type}

namespace Switch

variable {T T' : Type*}

structure Realizes (S : Switch B M) (ev : Finset (FinEmb K B.p))
    (sh : FinEmb K B.p → M → u.Γ) (a : VPlace K B.p → M → T) : Prop where
  mass : (Nat.card (FinEmb K B.p) : ℝ) ≤ ev.card * (2 * u.X ^ 40)
  branches (w) : w ∈ ev → ∃ A : Finset Gal(K/ℚ),
    (1 - 1 / u.X) * (Nat.card Gal(K/ℚ) : ℝ) ≤ A.card ∧
    ∀ σ ∈ A, S.CanShift w σ (a (VPlace.mk (w.comp σ))) (sh w)

theorem Realizes.mono {S : Switch B M} {ev sh a} (h : S.Realizes ev sh (T := T) a)
    {a' : VPlace K B.p → M → T'} (f : VPlace K B.p → T' → T)
    (hf : ∀ v m, f v (a' v m) = a v m) : S.Realizes ev sh a' where
  mass := h.mass
  branches w hw := by
    obtain ⟨A, hA, h'⟩ := h.branches w hw
    refine ⟨A, hA, fun σ hσ => ?_⟩
    obtain ⟨t, ht, χ, hχ⟩ := h' σ hσ
    refine ⟨t, ht, χ ∘ f (VPlace.mk (w.comp σ)), fun m => ?_⟩
    rw [Function.comp_apply, hf, hχ]

end Switch

namespace Arena

/-- Offsets in this common arithmetic arena. -/
abbrev Offsets (B : Arena E u K) := VPlace K B.p → Fin u.d → u.Γ

/-- The event-dependent target of the switch. -/
def target (B : Arena E u K) (q : B.Offsets) (x : M → u.Box) (b : M → Fin u.r) (τ : u.Γ)
    (ℓ : Bool) (w : FinEmb K B.p) (m : M) : u.Γ :=
  horiz (q (VPlace.mk w)) (x m) + (if ℓ then (b m : ℕ) • τ else 0)

/-- Simultaneous availability of all switches. -/
def Prepared (B : Arena E u K) (q : B.Offsets) : Prop :=
  ∀ e, IsEdge e →
    ∀ (τ : u.Γ) (M : Type) (x : M → u.Box) (z : M → u.Γ) (b : M → Fin u.r),
    ∃ S : Switch B M, ∀ ℓ : Bool, ∃ ev,
      S.Realizes ev (B.target q x b τ ℓ) (fun v m => tag (q v) e (x m) (z m) (b m))

end Arena

def SeedOutput (E : Geo) (u : Param) : Prop :=
  ∃ (K : Amb) (_ : NumberField K) (_ : IsGalois ℚ K)
    (B : Arena E u K) (q : B.Offsets), B.Prepared q

end OAI.NumberTheory.ShaFiniteness
