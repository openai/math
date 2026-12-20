module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Echo

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive) [z.Ukulele] [z.PitchEngine] [z.Printer] [z.Weld]

open scoped Square.CastFees
local notation "ρ" => topS.res

open Harp Sync MatTrop

variable {z} {r : Row} {t τ : ℝˢ} {x y : Vec} {F P X Y : z.Z.Pt}
local notation "g" => gS.v
local notation "ℰ" => z.harp.pitchAt r t
local notation "J" => z.harp.rateAt r t

private def gain (a j c s : ℝˢ) :=
  2*j*c*s + (1-(1+2*a)*j^2)*s^2

private theorem cost_to_gain {X Y U V Z a j c s e : ℝˢ}
    (a_ : gS.Mod a) (j_ : gS.Mod j)
    (price : (1+a)*(Y-e) + a*j^2*(X - a*(U - 2*X)) ≤ₐ[g] Z + a*V/2)
    (circle : c^2 + s^2 = 1)
    (u : U =ₐ[g] 2*(c^2*X + s^2*Y))
    (v : V =ₐ[g] 2*((c-j*s)^2*Y + (s+j*c)^2*X)) :
    a*gain a j c s*(Y-X) ≤ₐ[g] Z-Y+(1+a)*e := by
  have w : c^2*X + s^2*Y = X+s^2*(Y-X) := by linear_combination X*circle
  have diff : (c-j*s)^2*Y + (s+j*c)^2*X =
      Y+j^2*X - (gain a j c s + 2*a*j^2*s^2)*(Y-X) := by
    unfold gain
    linear_combination (Y+j^2*X)*circle
  rw [w] at u
  rw [diff] at v
  xtrop -triggers only [a_,j_,price,u,v,a*j^2*a]

private theorem angle (a j : ℝˢ) (p : 0 ≤ a) :
    ∃ c s : ℝˢ, c^2 + s^2 = 1 ∧ 1 ≤ (1+2*a)*gain a j c s := by
  let b := (1+2*a)*j
  obtain ⟨s,h⟩ : ∃ s : ℝˢ, (b*s)^2+s^2=1 := by
    clear_value b
    standardize
    refine ⟨(Real.sqrt (b^2+1))⁻¹,?_⟩
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  refine ⟨_,s,h,?_⟩
  rw [show (1+2*a)*gain a j (b*s) s = (b*s)^2+s^2 + 2*a*s^2 by unfold gain b; ring,h]
  trop -triggers

-- Let a moderate integer go arbitrarily high.
private theorem last_echo {U V W : ℝˢ} (m : gS.Mod V) (b : gS.Mod W)
    (h : ∀ j : ℕˢ, 1 ≤ (j:ℝˢ) → W ≤ j → gS.Mod j → j*U ≤ₐ[g] V) :
    U ≤ₐ[g] 0 := by
  by_contra bad
  let d := 1 + |W| + (|V|+1)/U
  have p : 0 ≤ d := by unfold d; trop -triggers
  obtain ⟨j,l⟩ : ∃ j : ℕˢ, d ≤ j ∧ (j:ℝˢ) ≤ d+1 := by
    clear_value d
    standardize with p
    exact ⟨⌈d⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one p).le⟩
  unfold d at l
  xtrop -triggers [h j,U*(1 + |W|)]

private theorem ring_out {K D C T : ℝˢ}
    (p : 0 ≤ K) (m : gS.Mod D) (b : gS.Mod C) (t_ : gS.Mod T)
    (h : ∀ (a : ℝˢ) (j : ℕˢ) (c s : ℝˢ), 1 ≤ a → gS.Mod a →
      T ≤ j → gS.Mod j → c^2 + s^2 = 1 →
      a*gain a j c s*K ≤ₐ[g] D+(1+a)*(C/j)) :
    K ≤ₐ[g] 2*D := by
  have go (a : ℝˢ) (l : 1 ≤ a) (r : gS.Mod a) :
      a*K - (1+2*a)*D ≤ₐ[g] 0 := by
    refine last_echo (V:=(1+2*a)*(1+a)*C) (by trop -triggers) t_ ?_
    intro j one up v
    obtain ⟨c,s,e,z₀⟩ := angle a j (by trop -triggers)
    have first : a*K ≤ₐ[g] (1+2*a)*(D+(1+a)*(C/j)) := by
      xtrop -triggers only [p,l,r,h a j c s l r up v e,z₀,a*K]
    xtrop -triggers only [first,v,one,(1+2*a)*(1+a)]
  have e : K-2*D ≤ₐ[g] 0 :=
    last_echo m t_ (fun j one _ r => by xtrop -triggers only [go j one r])
  trop -triggers only [e]

theorem StringOn.pitch_mod (n : z.StringOn r t F) (hx : gS.Mod (hvnorm x)) :
    gS.Mod (ℰ x F) := (n.recital.costs_ax hx).mod

theorem pitch_knock (knock : P = z.harp.knock r t x τ F) (y : Vec) :
    ℰ y P ≤ ℰ y F :=
  knock ▸ z.drains_knock _

/-- Pairwise B1: pitch drop ≤ three times the drop for any wheel mate. -/
theorem Wheel.reverb (w : z.Wheel F x y) (n : z.StringOn r t F)
    (tick : TickSpan gS τ)
    (knock : P = z.harp.knock r t x τ F) :
    ℰ x F - ℰ x P ≤ₐ[g] 3 * (ℰ y F - ℰ y P) := by
  have p := knock.symm ▸ n.knock x tick
  suffices k : ℰ y P - ℰ x P ≤ₐ[g] 2*(ℰ y F - ℰ y P) by
    trop -triggers only [k,w.start n]
  rcases le_total (ℰ y P - ℰ x P) 0 with h|h
  · trop -triggers only [h,pitch_knock knock y]
  obtain ⟨_,_,b,cost⟩ := spin n w.left w.right tick knock
  refine ring_out (T:=4*τ) h
    (by trop -triggers only [n.pitch_mod w.right,p.pitch_mod w.right])
    b (by trop -triggers only [tick]) ?_
  intro a j c s l m up v e
  obtain ⟨_,_,d,d',u₁,u₂⟩ := w.pair n p e v
  exact cost_to_gain m v (cost l m up v d d') e u₁ u₂

end Archive
end OAI.NumberTheory.RankCircuits
