module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Blocks
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Precision games

Fixed base prime and representation; one outermost ultralimit with two
well-separated speeds (P7 weighted). In the rational effectivity argument
the slower speed is unnecessary: suffix precision in proportion to total is
small but fixed.

These tests serve as interface. If quantitative separation fails, then
the representation is W-tested. If we have genuine integral trace
approximants, it is both W- and E-tested. The predicate `Arsenal` packages
the output of an arithmetic construction on such approximants; being
W-tested rules out a certain Padé obstruction and implies de Rham; being
E-tested also rules out a second obstruction and implies effectivity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open Filter

/-- Precision and prefixes, in p-digits. -/
structure Stage where
  m : ℕ
  b : ℕ
  kx : ℕ
  ky : ℕ
  m_ge : 2 ≤ m
  kx_pos : 0 < kx
  kx_le : kx ≤ ky
  ky_lt : ky < b

namespace Stage

variable (s : Stage)

theorem ky_pos : 0 < s.ky := s.kx_pos.trans_le s.kx_le

theorem m_pos : 0 < s.m := lt_of_lt_of_le (by decide) s.m_ge

theorem b_pos : 0 < s.b := s.ky_pos.trans s.ky_lt

instance : NeZero s.m := ⟨s.m_pos.ne'⟩

instance : NeZero s.b := ⟨s.b_pos.ne'⟩

end Stage

/-- One outer ultralimit, precision going to infinity. -/
structure Run where
  u : UFrame ℕ
  s : ℕ → Stage
  m_top : Tendsto (fun i => (s i).m) u.f atTop
  b_top : Tendsto (fun i => (s i).b) u.f atTop

instance (r : Run) : r.u.CI where exists_tendsto := ⟨_, r.m_top⟩

/-- Here the Padé order
will be `k * n`; `k` is a fixed denominator. -/
structure Run.IsW (r : Run) (C k : ℕ) (n : ℕ → ℕ) : Prop where
  n_top : Tendsto n r.u.f atTop
  m_large (f : ℕ → ℕ) : ∀ᶠ i in r.u.f, f (n i) ≤ (r.s i).m
  b (i : ℕ) : (r.s i).b = C * k * n i * (r.s i).m
  ky (i : ℕ) : (r.s i).b - (r.s i).ky = (k - 1) * n i * (r.s i).m
  kx (i : ℕ) : (r.s i).kx = (r.s i).ky

structure Run.IsE (r : Run) (c l κ : ℕ) : Prop where
  b (i : ℕ) : (r.s i).b = κ * (r.s i).m
  ky (i : ℕ) : (r.s i).ky = (κ - l) * (r.s i).m
  kx (i : ℕ) : (r.s i).kx = (κ - l - c) * (r.s i).m

/-- Interface parameter packaging arithmetic construction results. -/
abbrev Arsenal := ∀ {p : ℕ} [Fact p.Prime], Blocks p → Run → Prop

variable {p : ℕ} [Fact p.Prime] (a : Arsenal) (B : Blocks p)

def TestedW : Prop :=
  ∀ C k : ℕ, 10 < C → 1 < k → ∃ (r : Run) (n : ℕ → ℕ), r.IsW C k n ∧ a B r

def TestedE : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ (l κ : ℕ), 0 < l → l + c < κ →
    ∃ r : Run, r.IsE c l κ ∧ a B r

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
