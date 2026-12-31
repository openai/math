module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Trial

/-!
# Routing

Sight infrastructure on a Bay, for a given passive grade system.
The quantitative conditions for a trial to transport our layouts
are expressed here. Sufficient trial precision is `t^200`, strength
budget `2^t`, and widths at most broad width divided by `Q^j`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay

open Filter ArithmeticGeometry.Langlands.Adic Sight

variable {r : Run}

/-- Physical setup of marker routes for a Bay. -/
structure Routing (b : Bay r) (X : GradeSeq UFrame.omega) where
  G : ℕ → Type
  [mul : ∀ i, Mul (G i)]
  H : ℕ → ℝ
  ρ (i : ℕ) : Gp r.P.p → G i
  L : LensSeq X b.S G H
  base (i : ℕ) (g : AbsGal r.P.F) : Line (G i) (H i) (b.B.shares i)

namespace Routing

attribute [instance] mul

variable {b : Bay r} {X : GradeSeq UFrame.omega} (s : Routing b X)

def line (i : ℕ) (θ : Harbor r.P) : Line (s.G i) (s.H i) (b.B.shares i) :=
  (s.base i θ.g).shift (θ.j * Real.log r.P.Q) (s.ρ i (r.P.base.galMap θ.h))

def route (θ : r.Ship) : Route s.G s.H b.B := fun i => s.line i (θ i)

def patch (θ : r.Ship) : GradeSeq.Patch s.L.plain b.B := s.L.patch (s.route θ)

/-- Routes of the untranslated base lines. -/
def home (g : ℕ → AbsGal r.P.F) : Route s.G s.H b.B := fun i => s.base i (g i)

structure Sound : Prop where
  full {w θ} : b.Resident w θ → s.L.Full (s.route θ) w
  clear (i : ℕ) {d : Drift r.P.p} (q : d.Trial) :
    (r.t i : ℝ) ^ 200 ≤ q.contact → Clear q (s.G i)
  strength (i g m) :
    (100 * 2 ^ r.t i : ℝ) * (b.W₁ i).val ≤
      ((s.base i g).mark m).order * Real.exp (((s.base i g).mark m).left)

variable {Key : ℕ → Drift r.P.p → Type*}

/-- Jensen transfer with passive analytic probes. -/
def Jensen (A : ∀ i, Bank (X.sys i) (Key i)) : Prop :=
  ∀ i, (s.L.lens i).Jensen (s.ρ i) (A i)

variable {s}

theorem Sound.patch {w θ} (h : s.Sound) (hr : b.Resident w θ) : (s.patch θ).Full w :=
  (h.full hr).full

/-! ## Trial width fit and shifts -/

private theorem off_eq {P : Spread} {k j : ℕ} (he : k = P.f * j) :
    (k : ℝ) * Real.log P.p = j * Real.log P.Q := by
  simp only [he, Spread.Q, P.q_eq, Nat.cast_mul, Nat.cast_pow, Real.log_pow]
  ring

private theorem Sound.mobile_bound (h : s.Sound) {i j k : ℕ} {w c : ℝ}
    (he : k = r.P.f * j) (hw : w * (r.P.Q : ℝ) ^ j ≤ (b.W₁ i).val)
    (hc : (r.t i : ℝ) ^ 200 ≤ c) (g m) :
    (100 * 2 ^ r.t i : ℝ) * w ≤
      ((s.base i g).mark m).order * Real.exp (((s.base i g).mark m).left -
        k * Real.log r.P.p) * c := by
  have hQ : 0 < (r.P.Q : ℝ) := by exact_mod_cast (one_lt_resCard _).trans' Nat.one_pos
  have hc' : 1 ≤ c := (one_le_pow₀ (Nat.one_le_cast.mpr (r.t_pos i))).trans hc
  rw [Real.exp_sub, off_eq he, Real.exp_nat_mul, Real.exp_log hQ,
    ← mul_div_assoc, div_mul_eq_mul_div]
  rw [le_div_iff₀ (pow_pos hQ j), mul_assoc]
  have h₀ := h.strength i g m
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans (h₀.trans ?_)
  exact le_mul_of_one_le_right ((mul_nonneg (by positivity) (b.W₁ i).property.le).trans h₀) hc'

variable {i : ℕ} {d : Drift r.P.p}
theorem Sound.mobile (h : s.Sound) (q : d.Trial) {j k : ℕ}
    (ht : q.dt = r.P.f * j) (hc : q.dc = r.P.f * k)
    (hq : (r.t i : ℝ) ^ 200 ≤ q.contact)
    {w v : ℝ} (hw : w * (r.P.Q : ℝ) ^ j ≤ (b.W₁ i).val)
    (hv : v * (r.P.Q : ℝ) ^ k ≤ (b.W₁ i).val)
    (g m) : Mobile q w v (2 ^ r.t i) ((s.base i g).mark m) :=
  ⟨h.mobile_bound ht hw hq g m, h.mobile_bound hc hv hq g m⟩

variable (s) {D : ℕ → Drift r.P.p} (q : ∀ i, (D i).Trial)

theorem src_eq (g : ℕ → AbsGal r.P.F) (i : ℕ) (x : (q i).U)
    {j : ℕ} {u : AbsGal r.P.L}
    (ht : (q i).dt = r.P.f * j) (hu : (q i).gt x = r.P.base.galMap u) :
    src (s.home g) s.ρ q i x = s.line i ⟨g i, j, u⟩ := by
  rw [src, hu, offT, off_eq ht]
  rfl

theorem tgt_eq (g : ℕ → AbsGal r.P.F) (i : ℕ)
    {k : ℕ} {u : AbsGal r.P.L}
    (hc : (q i).dc = r.P.f * k) (hu : (q i).gc = r.P.base.galMap u) :
    tgt (s.home g) s.ρ q i = s.line i ⟨g i, k, u⟩ := by
  rw [tgt, hu, offC, off_eq hc]
  rfl

end Routing

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay
