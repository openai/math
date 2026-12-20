/- Changed for OAI.NumberTheory.EllipticRank: testability. -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Book.Basic
public import OAI.NumberTheory.RankCircuits.NSA.Mix

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z}

/-- Trial: a probability law with robust atoms everywhere. -/
structure Trial (k : Setup z) where
  D : NSA.Obj.{0}
  [testable : Testable D]
  dist : HDist D
  robust : ∃ c : z.G.R, 0 ≤ c ∧ k.W.Mod c ∧
    ∀ f : D → z.G.R, Legal f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ c * rexpect dist f)

attribute [instance] Trial.testable

namespace Trial

variable (u v : Trial k)

abbrev avg := rexpect (G := z.G) u.dist

instance : Nonempty u.D := HDist.nonempty u.dist

def prod : Trial k where
  D := u.D ×ᵢ v.D
  dist := HDist.prod u.dist v.dist
  robust := by
    obtain ⟨b,b₀,bm,hb⟩ := u.robust
    obtain ⟨c,c₀,cm,hc⟩ := v.robust
    refine ⟨c*b,mul_nonneg c₀ b₀, by rtrop,fun f hf hp x => ?_⟩
    rw [rexpect_prod _ _ hf,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb _ (by legal)
      (fun _ => by focus_sum; exact fun _ => hp _) (ifst x)) c₀)
    simpa only [ipair_eta] using hc _ (by legal) (fun y => hp (ipair (ifst x) y)) (isnd x)

theorem prod_avg {f} (hf : Legal f) :
    (u.prod v).avg f = u.avg fun x => v.avg fun y => f (ipair x y) :=
  rexpect_prod u.dist v.dist hf

@[simp] theorem avg_const (c) : u.avg (fun _ => c) = c := rexpect_const u.dist c

theorem swap (f : u.D → v.D → z.G.R) (hf : Legal f := by legal) :
    u.avg (fun x => v.avg (f x)) = v.avg fun y => u.avg fun x => f x y :=
  reval_comm (HDist.measure u.dist) (HDist.measure v.dist) hf

@[legal] theorem legal_avg : Legal u.avg := by legal

/-! ## Coin -/

structure Light (k : Setup z) (p : z.G.R) : Prop where
  pos : 0 < p
  bound : p ≤ 2/3
  small : k.W.Mod (p⁻¹ : z.G.R)

namespace Light

abbrev bit := fixed Bool

theorem sides (b : bit) : b = std true ∨ b = std false := by
  standardize; cases b <;> simp

variable {p : z.G.R} (h : Light k p)

def mixture (p : z.G.R) : Mix z.G bit :=
  (Mix.atom (std true)).scale p.val p.mod +
  (Mix.atom (std false)).scale (1-p.val) (by rtrop)

def pmf : HDist bit :=
  HDist.mk (mixture p).raw (by
    change HMeasure.mass (HMeasure.scale _ (HMeasure.dirac _) +
      HMeasure.scale _ (HMeasure.dirac _)) = _
    simp
    rtrop [h.pos,h.bound])

theorem formula {f : bit → z.G.R} (hf : Legal f) :
    rexpect h.pmf f = p * f (std true) + (1-p) * f (std false) := by
  rw [rexpect]
  unfold pmf
  simp only [HDist.measure_mk]
  change (mixture p).eval f = _
  rw [mixture, Mix.add_eval _ _ hf, Mix.scale_eval _ _ _ hf, Mix.scale_eval _ _ _ hf,
      Mix.atom_eval _ hf, Mix.atom_eval _ hf]
  xrtrop only [h.pos,h.bound]

def coin : Trial k where
  D := bit
  dist := h.pmf
  robust := by
    refine ⟨p⁻¹+3, by cash [h.pos],by rtrop [h.small], fun f hf hp b => ?_⟩
    rw [formula h hf]
    rcases sides b with rfl|rfl <;> cash only [h.pos,h.bound,hp (std true),hp (std false)]

theorem conditioned (b : Bool) (f : bit → z.G.R) (hf : Legal f := by legal) :
    h.coin.avg (fun x => if x = std b then f x else 0) =
      (if b then p else 1-p) * f (std b) := by
  change rexpect h.pmf _ = _
  rw [formula h (by legal)]
  cases b <;> simp <;> exact fun h => nomatch std_inj.mp h

theorem half (k : Setup z) : Light k (1/2) := ⟨by cash,by cash,by rtrop⟩

end Light

instance : Nonempty (Trial k) := ⟨(Light.half k).coin⟩

end Trial

end OAI.NumberTheory.RankCircuits.SQ.Setup
