module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Finite-cost limits

Elementary balls calculus, for passing ordinary coordinates to local
completions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.OC

open Filter

/-- Increasing real filtration of an additive group. -/
structure Gauge (A : Type*) [AddCommGroup A] where
  ball : A → ℝ → Prop
  mono {x a b} : ball x a → a ≤ b → ball x b
  add {x y a} : ball x a → ball y a → ball (x+y) a
  neg {x a} : ball x a → ball (-x) a
  zero (a) : ball 0 a

namespace Gauge

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable (g : Gauge A) (h : Gauge B) (k : Gauge C)

theorem symm {x y t} (p : g.ball (x-y) t) : g.ball (y-x) t :=
  neg_sub x y ▸ g.neg p

theorem trans {x y z t} (p : g.ball (x-y) t) (q : g.ball (y-z) t) : g.ball (x-z) t := by
  rw [← sub_add_sub_cancel x y z]
  exact g.add p q

/-- Convergence with finite-cost limit. -/
structure Lim (u : ℝ → A) (x : A) : Prop where
  finite : ∃ t, g.ball x t
  lim (t) : ∀ᶠ i in atBot, g.ball (u i - x) t

variable {g h k}
variable {u : ℝ → A} {v : ℝ → B} {x : A} {y : B}

theorem Lim.congr {w} (p : g.Lim u x) (e : ∀ i, u i = w i) : g.Lim w x :=
  funext e ▸ p

theorem Lim.diff {z} (p : g.Lim u x) (q : g.Lim u z) (t) : g.ball (x-z) t := by
  obtain ⟨i,a,b⟩ := ((p.lim t).and (q.lim t)).exists
  exact g.trans (g.symm a) b

theorem Lim.ball (p : g.Lim u x) {t} (e : g.ball x t) :
    ∀ᶠ i in atBot, g.ball (u i) t :=
  (p.lim t).mono fun i b => by
    rw [← sub_add_cancel (u i) x]
    exact g.add b e

theorem Lim.add {w z} (p : g.Lim u x) (q : g.Lim w z) : g.Lim (fun i => u i + w i) (x + z) := by
  obtain ⟨a, ha⟩ := p.finite
  obtain ⟨b, hb⟩ := q.finite
  constructor
  · exact ⟨_, g.add (g.mono ha (le_max_left a b)) (g.mono hb (le_max_right a b))⟩
  intro t
  exact ((p.lim t).and (q.lim t)).mono fun i e => by
    rw [add_sub_add_comm]
    exact g.add e.1 e.2

theorem Lim.bilinear (p : g.Lim u x) (q : h.Lim v y)
    (m : A → B → C)
    (l : ∀ a a' b, m (a+a') b = m a b + m a' b)
    (r : ∀ a b b', m a (b+b') = m a b + m a b')
    (bound : ∀ {a b s t}, g.ball a s → h.ball b t → k.ball (m a b) (s+t)) :
    k.Lim (fun i => m (u i) (v i)) (m x y) := by
  obtain ⟨a, ha⟩ := p.finite
  obtain ⟨b, hb⟩ := q.finite
  refine ⟨⟨_,bound ha hb⟩, fun t => ?_⟩
  refine ((p.lim (t-b)).and ((q.lim (t-a)).and (q.ball hb))).mono ?_
  rintro i ⟨e,f,d⟩
  apply k.trans (y := m x (v i))
  · have z := bound e d
    rw [sub_add_cancel] at z
    rwa [show m (u i) (v i) - m x (v i) = m (u i - x) (v i) by
      rw [sub_eq_iff_eq_add, ← l, sub_add_cancel]]
  · have z := bound ha f
    rw [add_comm a, sub_add_cancel] at z
    rwa [show m x (v i) - m x y = m x (v i - y) by
      rw [sub_eq_iff_eq_add, ← r, sub_add_cancel]]

/-- Dense extension at a point, target complete. -/
theorem extension
    {D : Type*} (f : D → A) (z : D → B)
    (lip : ∀ i j t, g.ball (f i - f j) t → h.ball (z i - z j) t)
    (approx : ∀ t, ∃ i, g.ball (f i - x) t)
    (complete : ∀ r : ℝ → B,
      (∀ t, ∃ y, ∀ᶠ i in atBot, h.ball (r i - y) t) →
      ∃ y, ∀ t, ∀ᶠ i in atBot, h.ball (r i - y) t) :
    ∃ y, ∀ i t, g.ball (x - f i) t → h.ball (y - z i) t := by
  let a t := (approx t).choose
  have b (t) : g.ball (f (a t) - x) t := (approx t).choose_spec
  have e (i t) (p : g.ball (x - f i) t) :
      ∀ᶠ k in atBot, h.ball (z (a k) - z i) t :=
    (eventually_le_atBot t).mono fun k hk =>
      lip _ _ _ (g.trans (g.mono (b k) hk) p)
  obtain ⟨y, hy⟩ := complete (fun k => z (a k))
    (fun t => ⟨_,e _ _ (g.symm (b t))⟩)
  refine ⟨y, fun i t p => ?_⟩
  obtain ⟨k, l, r⟩ := ((hy t).and (e i t p)).exists
  exact h.trans (h.symm l) r

end Gauge
end OAI.NumberTheory.Langlands.OC
