module

public import OAI.NumberTheory.ShaFiniteness.Terminal.Winnable
public import OAI.NumberTheory.ShaAV.SF.Layout
public import OAI.NumberTheory.ShaFiniteness.Tensor.Interface

/- Modified from ShaFiniteness.Assembly.Trial; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

/-- Testing dimensions. -/
structure DimensionsV (u : ParamV) (n k : ℕ) : Prop where
  blocks : (n : ℝ) = (u.Y : ℝ) ^ 40
  digits : (k : ℝ) = u.steps

/-- Target merit (includes n factor). -/
@[money_unfold] def targetV (u : ParamV) : ℝ := (u.Y : ℝ) ^ 31

@[money_unfold] def multiplierV (u : ParamV) : ℝ := u.P * u.L / √u.h

/-- Extra shrinkage compared to the unit signal, paying for unclip tails. -/
@[money_unfold] def shrinkV (u : ParamV) : ℝ := 1 / (u.Y : ℝ) ^ 4

@[money_unfold] def normerV (u : ParamV) : ℝ := shrinkV u * (√u.g)⁻¹

lemma normer_posV {u : ParamV} : 0 < normerV u := by money

section

variable (u : ParamV) (n k : ℕ)

/-- Marker word: full packet contents, one packet per step. -/
abbrev WordV := Step n k → (u.Box × u.Γ) × Fin u.r

/-- Alphabet of the joint tag reading a_v. -/
abbrev TagsV := Step n k → u.Γ

variable {u n k}

def tagsV (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (w : WordV u n k) : TagsV u n k :=
  fun step => tagV q e (w step).1.1 (w step).1.2 (w step).2

def offsetV (τ : Fin k → u.Γ) (step : Step n k) (ℓ : Bool)
    (f : u.Box → u.Γ) (w : WordV u n k) : u.Γ :=
  f (w step).1.1 + (if ℓ then ((w step).2 : ℕ) • τ step.2 else 0)

def movesV (l : LayoutV u (WordV u n k)) (τ : Fin k → u.Γ) : Moves n k :=
  fun step ℓ => range fun f => l.shift (offsetV τ step ℓ f)

end

variable [FlagTheory.{1}] {u : ParamV} {n k : ℕ}
  {V B : Type} [Fintype V] {w : V → ℝ}

def testRV (s : Site w B) (q : V → Fin u.d → u.Γ)
    (l : LayoutV u (WordV u n k)) (e : Fin u.d → ℤ) (v : V) : s.X :=
  dil (multiplierV u) (s.meter.read (tagsV (q v) e ∘ l.mark))

def signalV (s : Site w B) {M : Type} (l : LayoutV u M) : s.X :=
  dil (normerV u) (s.meter.read l.y)

/-- Simultaneous availability on this site (at all edges, for an entire batch at once). -/
def ReadyV (s : Site w B) (q : V → Fin u.d → u.Γ)
    (bill : ℚ → (B → ℝ) → ℝ) : Prop :=
  ∀ n k, DimensionsV u n k →
  ∀ (l : LayoutV u (WordV u n k)) (τ : Fin k → u.Γ) (e : Fin u.d → ℤ),
    IsEdgeV e → (∀ v, Balanced (tagsV (q v) e ∘ l.mark)) →
      Winnable s.meter (movesV l τ) (signalV s l)
        (s.leaf (testRV s q l e)) (fun a => bill a s.budget ≤ 21) (targetV u)

end Assembly
end OAI.NumberTheory.ShaFiniteness
