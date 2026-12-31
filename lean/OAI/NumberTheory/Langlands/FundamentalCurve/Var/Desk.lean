module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pledge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Toll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Regulated

/-!
# Desk

At one green machine, a pulse (and anchor placement) serves
as cashier. Each cut faces dimension tolls. Diagonal toll scaled
will represent lost rank per unit cost. Exchange along passive morphisms
uses actual sales.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {X E F G H I J K : N}

open Wings
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m n : Machine D.P}

structure Desk (V : Voice D) (n : Machine D.P) where
  v : V.Regulated
  hn : D.Green n
  A : Shape
  p : V.Air A
  live : V.live p = true
  f : A.pos ↪ n.A.pos

namespace Desk
variable (d : Desk V n)

def cost := D.cost n (V.col d.p) d.f

abbrev Sells (t w : ℝ) (x : Plug D.P d.A) := V.Sale d.p (t+d.cost) w x

/-- Toll (prenormalized). -/
def fee (t s : ℝ) (U : Sb (n.amb ⊗ₒ E)) :=
  t * rk U - V.bid n d.p d.f t (levy t s U) * D.S.total n

abbrev plug (x : Plug D.P d.A) := x.plug d.f

variable {t s : ℝ}
variable {U Z : Sb (n.amb ⊗ₒ E)} {T : Sb (n.amb ⊗ₒ F)}

lemma receipt (hu : D.Scope n U) (ht : 0 ≤ t+s)
    {w x} (p : d.Sells t w x) {l} (hl : l = t+s) (hw : l ≤ w) :
    d.fee t s U = t * rk U -
      rk (pledge (D.S.link n (.leaf (d.plug x))) (D.L.window x.stamp 0 l).map U) := by
  subst l
  have e := p.quote d.f [((0,t+s), U)] d.hn (by simpa)
    (by simp [Folio.Fits,ht,hw])
  rw [show t + d.cost - D.cost _ _ _ = t from add_sub_cancel_right ..] at e
  simp only [Folio.fees,List.map_cons,List.map_nil, sub_zero] at e
  rw [fee, levy, e, div_mul_cancel₀ _ (D.jewel.positive d.hn).ne']; rfl

lemma exchange (hu : D.Scope n U) (hv : D.Scope n T) (ht : 0 ≤ t+s) (g : Mor E F) :
    d.fee t s (low (n.amb ◁ₐ g) U T) + d.fee t s (high (n.amb ◁ₐ g) U T) ≤
      d.fee t s U + d.fee t s T := by
  let w := max (max (t+s) 1) (t+d.cost)
  obtain ⟨x,p⟩ := d.v.sale d.p (t+d.cost) w d.live (le_max_right ..)
    ((zero_lt_one.trans_le (le_max_right _ _)).trans_le (le_max_left ..))
  have hw : t+s ≤ w := (le_max_left ..).trans (le_max_left ..)
  rw [d.receipt hu ht p rfl hw, d.receipt hv ht p rfl hw,
    d.receipt (U := low (n.amb ◁ₐ g) U T) (inf_le_left.trans hu) ht p rfl hw, d.receipt (lid_high hu hv g) ht p rfl hw,
    sub_add_sub_comm, ← mul_add, rk_sort, mul_add, sub_add_sub_comm]
  exact sub_le_sub_left (pledge.exchange ..) _

lemma lattice (hu : D.Scope n U) (hv : D.Scope n Z) (ht : 0 ≤ t+s) :
    d.fee t s (U ⊓ Z) + d.fee t s (U ⊔ Z) ≤ d.fee t s U + d.fee t s Z := by
  simpa [low,high] using d.exchange hu hv ht (aid _)

lemma amp (hu : D.Scope n U) (t s) (F : N) :
    d.fee t s (wing U (⊤ : Sb F)) = d.fee t s U * len N F := by
  rw [fee, wing_top_rank, show levy t s (wing U (⊤ : Sb F)) =
    (levy t s U).refMap (wing · ⊤) from rfl, d.v.amp d.hn d.p d.f F t _ (uses_levy hu t s), fee]
  ring

lemma like (P : V.Model n d.p d.f E) (hu : D.Scope n U) (t s) :
    d.fee t s U = toll P.φ t s (P.see U) := by
  rw [fee,toll,P.rank hu,P.cost]; rfl

lemma mono (hu : D.Scope n U) (h : 0 ≤ t+s) {t' s'} (ht : t ≤ t') (hs : s ≤ s') :
    d.fee t s U ≤ d.fee t' s' U := by
  obtain ⟨P⟩ := d.v.model d.hn d.p d.f E
  rw [d.like P hu,d.like P hu]
  exact toll.mono _ h ht hs _

lemma lip (hu : D.Scope n U) (hz : D.Scope n Z) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    d.fee t s U ≤ d.fee t s Z + (t * gap U Z + s * gap Z U) := by
  obtain ⟨P⟩ := d.v.model d.hn d.p d.f E
  rw [d.like P hu,d.like P hz]
  refine (toll.lip P.φ ht hs (P.see U) (P.see Z)).trans ?_
  unfold gap
  rw [← P.inf, ← P.inf, P.rank hu,P.rank hz,
    P.rank (inf_le_left.trans hu),P.rank (inf_le_left.trans hz)]

lemma nonneg (hu : D.Scope n U) (ht : 0 ≤ t) (hs : 0 ≤ s) : 0 ≤ d.fee t s U := by
  obtain ⟨P⟩ := d.v.model d.hn d.p d.f E
  rw [d.like P hu]
  exact toll.nonneg _ P.nonpos ht hs _

lemma bot (E) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    d.fee t s (⊥ : Sb (n.amb ⊗ₒ E)) = 0 := by
  refine le_antisymm ?_ (d.nonneg bot_le ht hs)
  obtain ⟨P⟩ := d.v.model d.hn d.p d.f E
  rw [d.like P bot_le, P.bot]
  have h := toll.lower P.φ (add_nonneg ht hs) ⊥
  rw [Degree.bot, EReal.coe_nonneg] at h
  exact neg_nonneg.mp h

lemma push (hu : D.Scope n U) (ht : 0 ≤ t) (hs : 0 ≤ s) (g : Mor E F) :
    d.fee t s ((n.amb ◁ₐ g).push U) ≤ d.fee t s U := by
  have h := d.exchange hu bot_le (add_nonneg ht hs) g
  rw [high,sup_bot_eq,d.bot _ ht hs,add_zero] at h
  exact (le_add_of_nonneg_left
    (d.nonneg (U := low _ U ⊥) (inf_le_left.trans hu) ht hs)).trans h

end Desk
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
