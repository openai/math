module

public import OAI.NumberTheory.Langlands.ULPlan.Sq
public import OAI.NumberTheory.Langlands.ULPlan.Eventually
public import OAI.NumberTheory.Langlands.LatticeModifications.Interval

/-!
# Passing raw washes to measured assemblies

Measurements can use different rank units on different sides. We take
the unbounded (extended-length) ultralimit after scaling lengths. This
allows ambient subquotient presentations in the raw terms to pass to
the limit directly.

In particular if raw washes have bounded net cost, a washed subobject
in the limit is well-defined. We can specialize incidence even if the
incidence only holds after assembly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Ac ENNReal Topology

variable {I : Type}

/-- Scaled length measurements. -/
structure Bulk (U : UFrame I) (C : I → Ac.{0}) [∀ i, Abel (C i)] [∀ i, Measured (C i)] where
  factor : I → ℝ
  nonneg : ∀ i, 0 ≤ factor i

variable {U : UFrame I} {C D : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [∀ i, Abel (D i)] [∀ i, Measured (D i)]

namespace Bulk

variable (b : Bulk U C)

def weight (i) : Length (C i) ℝ≥0∞ :=
  (len (C i)).en.eScale (.ofReal (b.factor i))

abbrev plan := U.huge b.weight

variable [Serre.Available.{0}]

@[instance_reducible] def obj (x : ∀ i, C i) : b.plan.cat :=
  b.plan.obj x trivial

omit [Serre.Available] in
theorem gap_weight {i} {X : C i} (S T : Sb X) :
    (b.plan.weight i).eGap S T = ENNReal.ofReal (b.factor i * gap S T) := by
  rw [ENNReal.ofReal_mul (b.nonneg i), Sb.gap_eq_rk]
  rfl

theorem sub_le_iff (X : b.plan.cat) (S T : ∀ i, Sb (X.rep i)) :
    b.plan.sub X S ≤ b.plan.sub X T ↔
      Tendsto (fun i => b.factor i * gap (S i) (T i)) U.f (𝓝 0) := by
  rw [ULPlan.sub_le_iff]
  simp_rw [gap_weight]
  constructor
  · intro h
    have h' : Tendsto (fun i => (ENNReal.ofReal (b.factor i * gap (S i) (T i))).toReal) U.f
        (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal (by simp)).comp h
    rw [ENNReal.toReal_zero] at h'
    exact h'.congr fun i => ENNReal.toReal_ofReal (mul_nonneg (b.nonneg i) (gap_nonneg ..))
  · intro h
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h

def Rises (d : Bulk U D) (s : I → ℝ) : Prop :=
  ∃ k : ℝ, ∀ᶠ i in U.f, d.factor i * s i ≤ k * b.factor i

theorem wash_le (d : Bulk U D) (X : b.plan.cat) (Y : d.plan.cat)
    (w : ∀ i, Wash (X.rep i) (Y.rep i))
    (h : b.Rises d (fun i => (w i).scale))
    {S T} (le : b.plan.sub X S ≤ b.plan.sub X T) :
    d.plan.sub Y (fun i => w i (S i)) ≤ d.plan.sub Y (fun i => w i (T i)) := by
  rw [b.sub_le_iff] at le
  rw [d.sub_le_iff]
  obtain ⟨k,h⟩ := h
  have u := le.const_mul k
  rw [mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall fun i => mul_nonneg (d.nonneg i) (gap_nonneg ..)) ?_
  filter_upwards [h] with i hi
  refine (mul_le_mul_of_nonneg_left ((w i).gap_le _ _) (d.nonneg i)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi (gap_nonneg ..)

theorem wash_eq (d : Bulk U D) (X : b.plan.cat) (Y : d.plan.cat)
    (w : ∀ i, Wash (X.rep i) (Y.rep i))
    (h : b.Rises d (fun i => (w i).scale))
    {S T} (eq : b.plan.sub X S = b.plan.sub X T) :
    d.plan.sub Y (fun i => w i (S i)) = d.plan.sub Y (fun i => w i (T i)) :=
  le_antisymm (b.wash_le d X Y w h eq.le) (b.wash_le d X Y w h eq.ge)


/-- Family of washes with bounded cost. -/
structure Rinse (d : Bulk U D) where
  X : b.plan.cat
  Y : d.plan.cat
  w : ∀ i, Wash (X.rep i) (Y.rep i)
  bound : b.Rises d (fun i => (w i).scale)

namespace Rinse

variable {b} {d : Bulk U D} (p s : b.Rinse d)

/-- Specialization on assembly cuts. -/
def down (T : Sb p.X) : Sb p.Y :=
  d.plan.sub p.Y fun i => p.w i (((b.plan.sub_surjective p.X) T).choose i)

theorem down_sub (T) :
    p.down (b.plan.sub p.X T) = d.plan.sub p.Y (fun i => p.w i (T i)) :=
  b.wash_eq d p.X p.Y _ p.bound ((b.plan.sub_surjective p.X) _).choose_spec

theorem mono : Monotone p.down := by
  intro S T h
  obtain ⟨S,rfl⟩ := b.plan.sub_surjective _ S
  obtain ⟨T,rfl⟩ := b.plan.sub_surjective _ T
  rw [down_sub, down_sub]
  exact b.wash_le d p.X p.Y _ p.bound h

@[simp] theorem down_top : p.down ⊤ = ⊤ := by
  rw [← b.plan.sub_top, p.down_sub]
  simp only [RankMono.map_top, ULPlan.sub_top]

@[simp] theorem down_bot : p.down ⊥ = ⊥ := by
  rw [← b.plan.sub_bot, p.down_sub]
  simp only [RankMono.map_bot, ULPlan.sub_bot]

/-- Wash-Follows after assembly. -/
def Tracks (f : Mor p.X s.X) (g : Mor p.Y s.Y) : Prop :=
  ∀ T, g.push (p.down T) ≤ s.down (f.push T)

theorem tracks (f : ∀ i, Mor (p.X.rep i) (s.X.rep i))
    (g : ∀ i, Mor (p.Y.rep i) (s.Y.rep i))
    (h : ∀ᶠ i in U.f, (p.w i).Follows (s.w i) (f i) (g i)) :
    p.Tracks s (b.plan.map p.X s.X f) (d.plan.map p.Y s.Y g) := by
  intro T
  obtain ⟨T,rfl⟩ := b.plan.sub_surjective _ T
  rw [p.down_sub, ← ULPlan.sub_push, ← ULPlan.sub_push, s.down_sub]
  exact d.plan.sub_mono_ae _ (h.mono fun i hi => hi _)

variable {p s} {f : Mor p.X s.X} {g : Mor p.Y s.Y}

theorem Tracks.inc (h : p.Tracks s f g) {S T} (inc : f.push S ≤ T) :
    g.push (p.down S) ≤ s.down T :=
  (h S).trans (s.mono inc)

theorem Tracks.zero (h : p.Tracks s f g) (hf : f = 0) : g = 0 := by
  have := h ⊤
  have hb : g.range ≤ ⊥ := by simpa [hf] using this
  apply Mor.ext
  intro x
  have := hb (show g x ∈ g.range from ⟨x,rfl⟩)
  simpa using this

structure Chart (p : b.Rinse d) where
  A : b.plan.cat
  B : d.plan.cat
  q : ∀ i, Sq (p.X.rep i) (A.rep i)
  r : ∀ i, Sq (p.Y.rep i) (B.rep i)
  paints : ∀ i, (p.w i).Paints (q i) (r i)

namespace Chart

variable (a : p.Chart) (c : s.Chart)


def home : Sq p.X a.A := b.plan.sq p.X a.A a.q
def away : Sq p.Y a.B := d.plan.sq p.Y a.B a.r

@[reducible] def piece : b.Rinse d where
  X := a.A
  Y := a.B
  w i := (a.paints i).sub
  bound := p.bound

theorem pull (T : Sb a.A) :
    p.down (a.home.pull T) = a.away.pull (a.piece.down T) := by
  obtain ⟨T,rfl⟩ := b.plan.sub_surjective _ T
  rw [home, away, a.piece.down_sub, ULPlan.sq_pull, ULPlan.sq_pull, down_sub]
  exact d.plan.sub_congr _ (fun i => ((a.paints i).pull _).symm)

theorem lo : p.down a.home.lo = a.away.lo := by
  rw [Sq.lo, a.pull, down_bot]
  rfl

theorem hi : p.down a.home.hi = a.away.hi := by
  rw [Sq.hi, a.pull, down_top]
  rfl

theorem carries (h : p.Tracks s f g) (k : a.home.Carries c.home f) :
    a.away.Carries c.away g where
  lo := by rw [← a.lo, ← c.lo]; exact h.inc k.lo
  hi := by rw [← a.hi, ← c.hi]; exact h.inc k.hi

theorem tracks (h : p.Tracks s f g) {u v}
    (su : a.home.Square c.home f u)
    (sv : a.away.Square c.away g v) :
    a.piece.Tracks c.piece u v := by
  intro T
  rw [sv.push_le_iff, ← a.pull, ← c.pull]
  exact h.inc (su.push_le_iff.mp le_rfl)

end Chart

end Rinse
end Bulk
end OAI.NumberTheory.Langlands.LatticeModifications
