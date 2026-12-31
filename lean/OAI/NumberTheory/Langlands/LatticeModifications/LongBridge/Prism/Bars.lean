module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Will

/-! Pane cuts and echoes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Filter Pane
open scoped ENNReal Topology
variable [Serre.Available.{0}] {I : Type} {g : PIT.Fog I} {d : Dial g}
variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}

namespace Prism

abbrev barLat (p : Prism A d) (a : A) (r : Grid) (i : ℕ) (x : ℝ) :=
  r.P p.M (p.L a) i x

/-- Pane position, pulled to ambient flat. -/
abbrev bar (p : Prism A d) (a : A) (r : Grid) (i : ℕ) (x : ℝ) :=
  d.get (p.barLat a r i x)

variable {p q : Prism A d} {a : A} {r : Grid} {i : ℕ} {x : ℝ}

omit [GeneralizedBooleanAlgebra A] in
lemma bar_zero : p.bar a r 0 x = p.slitCut a r.j x := rfl

omit [GeneralizedBooleanAlgebra A] in
lemma bar_succ : p.bar a r (i+1) x =
    p.bar a r i x ⊓ p.slitCut a (r.k i) (x + r.s (i+1)) :=
  d.get_inf _ _

/-- Sends slits within budget. -/
structure Lease (p q : Prism A d) (Ω : A) (j : ℚ) (f : Mor p.X q.X) : Prop where
  base : f.push p.m ≤ q.m
  slit {a : A} (le : a ≤ Ω) {b : ℚ} (hb : b ∈ Set.Ioc 0 j) {x : ℝ} (hx : 0 ≤ x) :
    f.push (p.slitCut a b x) ≤ q.slitCut a b x

variable {j : ℚ} {f : Mor p.X q.X}

lemma Lease.bar (pos : 0 < j) (h : Lease p q Ω j f) (fit : FitsGrid j r)
    (le : a ≤ Ω) (hi : i ≤ r.n) (hx : 0 ≤ x) :
    f.push (p.bar a r i x) ≤ q.bar a r i x := by
  induction i with
  | zero =>
    rw [bar_zero, bar_zero, fit.j_eq]
    exact h.slit le ⟨pos, le_rfl⟩ hx
  | succ i ih =>
    obtain ⟨b,e,hb⟩ := fit.step (show i < _ from hi)
    rw [bar_succ, bar_succ, e]
    exact le_inf ((f.push_mono inf_le_left).trans (ih (Nat.le_of_succ_le hi)))
      ((f.push_mono inf_le_right).trans (h.slit le hb (add_nonneg hx (r.s_nonneg _))))

variable [g.U.CI]

lemma lease {c : Clock} {s : Scope μ Ω} (hc : c.Valid) (pos : 0 < j)
    (hp : ∀ b ∈ Set.Ioc 0 j, p.Fenced μ b)
    (hq : ∀ b ∈ Set.Ioc 0 j, q.Fenced μ b)
    (h : ∀ b ∈ Set.Ioc 0 j, Pledge p q c s b f) :
    Lease p q Ω j f where
  base := (h j ⟨pos, le_rfl⟩).base
  slit {_} le {_} hb {_} hx := (h _ hb).will (hp _ hb) (hq _ hb) hc hb.1 le hx

/-- Local reach, no fee cap. -/
structure Line (p : Prism A d) (a : A) : Prop extends p.Built where
  reach : Reach p.M (p.L a)

omit [g.U.CI] in
lemma Fenced.line (h : p.Fenced μ j) (a : A) : p.Line a := ⟨h.toBuilt, h.lens.reach a⟩

namespace Line

omit [GeneralizedBooleanAlgebra A]
variable (h : p.Line a)
include h
variable {b w y : ℝ}

lemma slit_le (hb : 0 ≤ b) (hx : 0 ≤ x) :
    p.slitCut a b x ≤ p.m :=
  d.get_mono ((h.reach.isSlit hb).le hx)

lemma slit_zero (hb : 0 ≤ b) : p.slitCut a b 0 = p.m :=
  congrArg d.get (h.reach.isSlit hb).zero

lemma slit_anti (hb : 0 ≤ b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    p.slitCut a b y ≤ p.slitCut a b x :=
  d.get_mono ((h.reach.isSlit hb).anti hx hxy)

lemma slit_clip (hb : 0 ≤ b) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    p.m ⊓ (d.τ w _).pull (p.slitCut a b (x+w)) = p.slitCut a b x := by
  unfold m slitCut
  rw [← d.get_move hw, ← d.get_inf]
  exact congrArg d.get ((h.reach.isSlit hb).delay' hx hw)

lemma slit_fill (hb : 0 ≤ b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    p.slitCut a b y ⊔ (d.τ x _).push p.m = p.slitCut a b x := by
  unfold slitCut m
  have v : p.film.ker b y a ≤ BL.base _ := ((h.reach.isSlit hb).le (hx.trans hxy)).trans h.le
  rw [← h.flat.get_move_neg hx h.le, ← h.flat.get_sup v]
  exact congrArg d.get ((h.reach.isSlit hb).short hx hxy)

lemma bar_le (hi : i ≤ r.n) (hx : 0 ≤ x) : p.bar a r i x ≤ p.m :=
  d.get_mono (r.le h.reach hi hx)

lemma bar_anti (hi : i ≤ r.n) (hx : 0 ≤ x) (hxy : x ≤ y) :
    p.bar a r i y ≤ p.bar a r i x :=
  d.get_mono (r.P_anti h.reach hi hx hxy)

lemma bar_clip (hi : i ≤ r.n) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    p.m ⊓ (d.τ w _).pull (p.bar a r i (x+w)) = p.bar a r i x := by
  induction i with
  | zero =>
    rw [bar_zero, bar_zero]
    exact h.slit_clip r.j_pos.le hx hw
  | succ i ih =>
    have k := Nat.le_of_succ_le hi
    rw [bar_succ, bar_succ, Mor.pull_inf, inf_inf_distrib_left,
      ih k, add_right_comm x w, h.slit_clip (r.k_nonneg k)
        (add_nonneg hx (r.s_nonneg _)) hw]

lemma cover (hi : i ≤ r.n) (hx : 0 ≤ x) (hy : x + r.s i ≤ y) :
    p.bar a r i x ⊔ p.slitCut a (r.k i) y = p.slitCut a (r.k i) (x+r.s i) := by
  have u : p.barLat a r i x ≤ BL.base _ := (r.le h.reach hi hx).trans h.le
  unfold bar slitCut
  rw [← h.flat.get_sup u]
  exact congrArg d.get (r.cover h.reach hi hx hy)

end Line
end Prism
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
