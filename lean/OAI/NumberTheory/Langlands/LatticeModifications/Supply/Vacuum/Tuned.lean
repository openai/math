module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Modulus

/-!
# Pitch budgets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


/-- One-pitch count budget. -/
structure Pad where
  n : ℕ
  limit : ℕ
  k : ℕ

def pad (d : Draft) (k : ℕ) : Pad := ⟨d.n, limit d k, k⟩

namespace Pad
variable (p : Pad)

def nDust : ℕ := (era p.n).card

def old : ℕ := p.nDust*p.limit

/-- Width bound in context (for initial width bound R). -/
def room (R : ℝ) := R + 2 * p.nDust

/-- Width bound on completion. -/
def height (R : ℝ) := 1 + p.k * p.room R

/-- Width bound through completion square and old edges. -/
def wall (R : ℝ) := p.room R + 2 * p.height R + 1

lemma room_pos {R} (h : 0 < R) : 0 < p.room R := by unfold room; positivity

lemma height_pos {R} (h : 0 < R) : 0 < p.height R := by unfold height room; positivity

lemma wall_pos {R} (h : 0 < R) : 0 < p.wall R := by unfold wall height room; positivity

/-- Count old vertices × (completion vertices + completion edges)
  plus old edges. -/
def count (t : Tune) : ℕ :=
  (2^p.old) * (t.size + Fintype.card (Edge (Fin t.size))) +
    (p.old * (2^p.old * 2^p.old))

end Pad

/-- Parameters. R is **actual** principal unary width bound; δ per-level error. -/
structure Settings where
  t : Tune
  R : ℝ
  Rpos : 0 < R
  δ : ℝ
  δpos : 0 < δ

namespace Settings
variable (P : Settings) (p : Pad)

def ε := P.δ / (p.count P.t + 1 : ℝ)

lemma εpos : 0 < P.ε p := div_pos P.δpos (by positivity)

lemma ε_le : P.ε p ≤ P.δ := div_le_self P.δpos.le (by simp)

lemma count_ε : (p.count P.t : ℝ) * P.ε p ≤ P.δ := by
  unfold ε; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [P.δpos]

structure Precise (σ : ℕ → (Col → ℝ) → ℝ) (s : ℕ) (b h : ℝ) : Prop where
  small {y z} : 0 ≤ y → (∀ c, y c ≤ p.height P.R) → 0 ≤ z → (∀ c, z c ≤ p.nDust * b) →
    σ s (y+z) - σ s y ≤ P.ε p
  grain : h ≤ P.t.grain (p.wall P.R) (P.ε p) b

lemma precise (v : Album) (s : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : ℝ, 0 < x → x ≤ b →
      ∃ g : ℝ, 0 < g ∧ ∀ y, y ≤ g → ∀ θ, P.Precise p (v.vol θ) s x y := by
  obtain ⟨b,b0,bs⟩ := width_modulus isCompact_univ (v.continuous s)
    (p.height P.R) (P.εpos p)
  refine ⟨b / (p.nDust+1 : ℝ), by positivity,fun x x0 xb =>
    ⟨_,(P.t.pos _ _ _ (p.wall_pos P.Rpos) (P.εpos p) x0).1,fun y hy θ => ⟨?_,hy⟩⟩⟩

  rw [le_div_iff₀ (by positivity)] at xb
  intro z w n m a c
  exact (abs_le.mp (bs θ trivial z w n m a fun k => (c k).trans (by linarith))).2

structure Tuned (T : Tray) (F : Face) (σ : ℕ → (Col → ℝ) → ℝ) : Prop
    extends Calendar T F where
  tall {p : Ticket} : p ∈ T → P.t.size ≤ p.draft.n
  price {p : Ticket} {s} : p ∈ T → s ∈ F.slots →
    let k := (page p s).card
    P.Precise (pad p.draft k) σ s (β p.draft k) (crumb p.draft k)

variable {I : Type} {U : UFrame I} {D : Deck U} {F : Face}

lemma tuned (h : D.Valid) (c : D.Covers F) (v : Album) :
    ∀ᶠ i in U.f, ∀ θ, P.Tuned (D.tray i) F (v.vol θ) := by
  have g : ∀ᶠ i in U.f, ∀ a ∈ D, P.t.size ≤ (a.ticket i).draft.n ∧
      ∀ s ∈ F.slots, ∀ θ, let q := a.ticket i; let k := (page q s).card
      P.Precise (pad q.draft k) (v.vol θ) s (β q.draft k) (crumb q.draft k) := by
    refine (eventually_all_finset D).mpr fun a ha =>
      ((h.growing ha).eventually (eventually_ge_atTop _)).and
        ((eventually_all_finset F.slots).mpr fun s _ => ?_)
    let k := (a.shape.onSlots {s}).card
    exact diagonal (h.tempo _ ha).design k
      (fun n m x y => ∀ θ, P.Precise ⟨n,m,k⟩ (v.vol θ) s x y)
      (fun n m => P.precise _ v s)

  filter_upwards [g, calendar h c] with i g f
  refine fun θ => ⟨f,?_,?_⟩
  · intro p m
    obtain ⟨_,a,rfl⟩ := mem_image.mp m
    exact (g _ a).1
  · intro p s m r
    obtain ⟨_,a,rfl⟩ := mem_image.mp m
    exact (g _ a).2 _ r θ

end Settings
end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
