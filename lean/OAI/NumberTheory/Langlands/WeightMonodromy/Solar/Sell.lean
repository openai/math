module

public import OAI.NumberTheory.Langlands.EN.GoodWorld

/-!
# Synchronized presentation of finite-height rays

Select some probe places. Traces there are *sold* at a cost if there is a
generic point of height at most the cost whose ray specializes correctly at
all probes. A certificate is the data of the point itself, necessarily
unique by even a single probe.

This file specifies an internal interface for this piece of geometry,
allowing conic addition, limit (both on locally flat sectors), and taking a
tensor factor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open EN Filter Topology

variable {K : LabelKit} {V : Type} {A B : Lab K}

structure Probes (W : World K V) where
  atPlace : V → Prop
  has : ∃ v, atPlace v
  pos : ∀ {v}, atPlace v → 0 < W.wt v

abbrev Frame (W : World K V) (A : Lab K) :=
  (v : V) → ℝ → State (W.loc v) A

namespace Probes

variable {W : World K V}

structure Ships (p : Probes W) (f : Frame W A) (a : ℝ) (x : State W.gen A) :
    Prop where
  cost : W.height x ≤ ↑a
  at_probe : ∀ v, p.atPlace v → ∀ {t}, 0 ≤ t → W.sun v (dilate t x) = f v t

def Sold (p : Probes W) (f : Frame W A) (a : ℝ) : Prop :=
  ∃ x, p.Ships f a x

def Linear (p : Probes W) (f g : Frame W A) : Prop :=
  ∀ v, p.atPlace v → ∀ {t}, 0 ≤ t → dist (f v t) (g v t) = t * dist (f v 1) (g v 1)

end Probes

structure Trading (W : World K V) : Prop where
  unique {A : Lab K} {p : Probes W} {f : Frame W A} {a b} {x y} :
    p.Ships f a x → p.Ships f b y → x = y
  add {A : Lab K} {p : Probes W} {f g : Frame W A} {a b} {x y}
      (hx : p.Ships f a x) (hy : p.Ships g b y) (hlin : p.Linear f g)
      {r : Frame W A} (hr : ∀ v, p.atPlace v → ∀ {t}, 0 ≤ t →
        interp (f v (2*t)) (g v (2*t)) (1/2) = r v t) :
    p.Ships r (a + b) (coneAdd x y)
  limit {A : Lab K} {p : Probes W} {f : ℕ → Frame W A} {a}
      (hf : ∀ n, p.Sold (f n) a) (hlin : ∀ i j, p.Linear (f i) (f j))
      {r : Frame W A} (hr : ∀ v, p.atPlace v → ∀ {t}, 0 ≤ t →
        Tendsto (fun n => f n v t) atTop (𝓝 (r v t))) :
    p.Sold r a
  pad (A B : Lab K) (p : Probes W) :
    p.Sold (A := A.prod B) (fun v t => 0 ⊗ₑ anchor (W.loc v) B t) 0
  left {A B : Lab K} {p : Probes W} {f : Frame W A} {g : Frame W B} {a} :
    p.Sold (fun v t => f v t ⊗ₑ g v t) a → p.Sold f a

class TradingAPI : Prop where
  ok (K : LabelKit) (V : Type) (W : World K V) [GoodWorld W] : Trading W

namespace Probes

variable {W : World K V} {p : Probes W} {f g r : Frame W A} {a b : ℝ}
  {x y : State W.gen A}

lemma Ships.mono (h : p.Ships f a x) (hab : a ≤ b) : p.Ships f b x :=
  ⟨h.cost.trans (EReal.coe_le_coe hab), h.at_probe⟩

lemma Ships.restrict (h : p.Ships f a x) (q : Probes W)
    (hq : ∀ v, q.atPlace v → p.atPlace v) : q.Ships f a x :=
  ⟨h.cost, fun v hv => h.at_probe v (hq _ hv)⟩

lemma Sold.mono (h : p.Sold f a) (hab : a ≤ b) : p.Sold f b := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, hx.mono hab⟩

lemma Sold.add (tr : Trading W) (hf : p.Sold f a) (hg : p.Sold g b)
    (hlin : p.Linear f g) (hr : ∀ v, p.atPlace v → ∀ {t}, 0 ≤ t →
      interp (f v (2*t)) (g v (2*t)) (1/2) = r v t) :
    p.Sold r (a + b) := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  exact ⟨_, tr.add hx hy hlin hr⟩

end Probes

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
