module

public import OAI.NumberTheory.ShaAV.Bridge.Protect
public import OAI.NumberTheory.ShaAV.Bridge.Encoding
public import OAI.NumberTheory.ShaAV.Twist.Ops
public import OAI.NumberTheory.ShaAV.Seed.Request
public import OAI.NumberTheory.ShaAV.Torus.API
public import OAI.NumberTheory.ShaAV.Metric.Group
import OAI.NumberTheory.ShaFiniteness.Seed.Often

/-!
# Simultaneous requests

Adapted from `ShaFiniteness.Spec`, particularly `Catalog`, `Reduction`.
This is where we collect the outputs for all jobs, made up front.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.ShaFiniteness.Seed (Often)

/-- The metric and height facts used below, in addition to MetricKit. -/
structure Facts (X : AV) : Prop where
  move : ∀ {q} (e e' : Pad q) {g : AutC}, X.Stable g →
    (∀ z, ‖e' (g z)‖ = ‖e z‖) → ∀ x y,
    X.chord (.fin e') (X.act g x) (X.act g y) = X.chord (.fin e) x y
  inertia : ∀ {q} (e : Pad q) {x g}, X.Rat alg x → X.Stable g → g ∈ inertia e →
    X.chord (.fin e) (X.act g x) x < 1
  zero : X.height 0 = 0
  act : ∀ {g x}, X.Stable g → X.Rat alg x → X.height (X.act g x) = X.height x
  sub : ∀ {x y}, X.Rat alg x → X.Rat alg y →
    X.height (x - y) ≤ 2 * (X.height x + X.height y)
  tors : ∀ {x y} (n : ℕ), X.Rat alg x → X.Rat alg y → 0 < n → n • y = 0 →
    X.height (x + y) = X.height x
  zsmul : ∀ (c : ℤ) {x}, X.Rat alg x → X.height (c • x) = (c : ℝ) ^ 2 * X.height x
  sum : ∀ {d : ℕ} {x : Fin d → X}, (∀ i, X.Rat alg (x i)) →
    X.height (∑ i, x i) ≤ d * ∑ i, X.height (x i)

abbrev Mark (X : AV) (u : ParamV) := u.Γ ≃+ X.torsion u.D

variable {X : AV} {F : Amb} {d : X.Defined F}
variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes} {m : Mark X u}

def mark (m : Mark X u) : u.Γ →+ X :=
  (X.torsion u.D).subtype.comp m.toAddMonoidHom

lemma mark_tors (m : Mark X u) (t) : u.D • mark m t = 0 := (m t).2

structure Good (X : AV) (F : Amb) [NumberField F] (q : Nat.Primes) : Prop where
  odd : q.val ≠ 2
  slack : ∀ e : Pad q, X.slack (.fin e) = 1
  unram : Unram F q

def near (X : AV) (e : Pad p) : AddSubgroup X where
  carrier := {x | X.gap (.fin e) x 0 < 1}
  zero_mem' := show X.gap _ _ _ < _ by simp
  neg_mem' := fun {x} hx => (X.gap_neg_zero _ x).trans_lt hx
  add_mem' := fun {x y} hx hy => by
    have h := X.gap_add (.fin e) x y 0 0
    rw [add_zero] at h
    exact h.trans_lt (max_lt hx hy)

def red (e : Pad p) : X →+ X ⧸ near X e := QuotientAddGroup.mk' _

lemma red_eq [MetricKit] [X.Algebraic] [X.Standard]
    {e : Pad p} (hs : X.slack (.fin e) = 1) (x y : X) :
    red e x = red e y ↔ X.chord (.fin e) x y < 1 := by
  rw [← sub_eq_zero, ← map_sub, ← X.gap_eq_chord hs, ← X.gap_sub_zero]
  exact QuotientAddGroup.eq_zero_iff _

/-- Reduction after subtracting the local center. -/
def Stamp (m : Mark X u) (e : Pad p) (T : Twist (X.auto d)) (x : X) (t : u.Γ) : Prop :=
  red e (x - T.ctr e) = red e (mark m t)

def Rates (p : Nat.Primes) (m : Mark X u) (T : Twist (X.auto d))
    (L : Amb) [NumberField L] (x : X) : Requests u → Prop
  | .inl _ => Often L (1 - (u.P ^ 200)⁻¹)
      (fun e : Pad p => ∃ t, Stamp m e T x t)
  | .inr j => ∀ ℓ, Often L u.f (fun e : Pad p => Stamp m e T x (j.shift ℓ))

def targetHeight : Requests u → ℝ
  | .inl _ => u.P ^ 2 / (u.D : ℝ) ^ 2
  | .inr _ => u.X ^ 20

/-- All requests and responses. -/
structure Catalog (d : X.Defined F) (S : Finset Nat.Primes) (p : Nat.Primes) (m : Mark X u) where
  T : Twist (X.auto d)
  period : ℕ
  timing : Timing S u p period
  killed : T.Killed period
  L : Requests u → Amb
  [nf : ∀ i, NumberField (L i)]
  point : Requests u → X
  fine (i) : Approx.Fine S u p (T.scale (scale i)) (L i) (point i)
  bound (i) : X.height (point i) ≤ targetHeight i
  rates (i) : Rates p m (T.scale (scale i)) (L i) (point i) i
  code : Encoding u

attribute [instance] Catalog.nf

lemma catalog [MetricKit] [X.Algebraic] [X.Standard]
    {T : Twist (X.auto d)} {M : ℕ} (m : Mark X u)
    (ht : Timing S u p M) (hk : T.Killed M)
    (hs : ∀ e : Pad p, X.slack (.fin e) = 1)
    (out : ∀ i : Requests u, Approx.Output S u p (T.scale (scale i))) :
    Nonempty (Catalog d S p m) := by
  have eq (e : Pad p) (T' : Twist (X.auto d)) x t :
      Stamp m e T' x t ↔ X.chord (.fin e) x (T'.ctr e + mark m t) < 1 := by
    rw [Stamp, map_sub, sub_eq_iff_eq_add, ← map_add, red_eq (hs e), add_comm]
  have get (i : Requests u) :
      ∃ (L : Amb) (_ : NumberField L) (x : X),
        Approx.Fine S u p (T.scale (scale i)) L x ∧
        X.height x ≤ targetHeight i ∧
        Rates p m (T.scale (scale i)) L x i := by
    have hh := out i
    cases i with
    | inl i =>
      obtain ⟨L, _, x, f, b, a⟩ := hh.1
      refine ⟨L, inferInstance, x, f, b, a.imp le_rfl ?_⟩
      rintro e ⟨τ, hτ, he⟩
      obtain ⟨t, ht⟩ := m.surjective ⟨_, hτ⟩
      refine ⟨t, ?_⟩
      rwa [eq, show mark m t = τ from congrArg Subtype.val ht]
    | inr j =>
      obtain ⟨L, _, x, f, b, a, c⟩ := hh.2 _ (mark_tors m j.τ)
      refine ⟨L, inferInstance, x, f, b, ?_⟩
      rintro (_ | _)
      · simpa only [eq, Job.shift, Bool.false_eq_true, ↓reduceIte, map_zero, add_zero] using a
      · simpa only [eq, Job.shift, ↓reduceIte] using c
  choose L nf x f b a using get
  exact ⟨⟨T, M, ht, hk, L, x, f, b, a, (encoding u).some⟩⟩

namespace Catalog

variable (C : Catalog d S p m)

lemma source (i) : Source S u p (C.L i) :=
  ⟨(C.fine i).unram, (C.fine i).logdeg, (C.fine i).disc, (C.fine i).exc⟩

def Holds (K : Amb) : Prop := ∀ i, C.L i ≤ K

lemma Holds.le {C : Catalog d S p m} {K} (h : C.Holds K) : F ≤ K :=
  (C.fine (.inl 0)).le.trans (h _)

lemma Holds.grid {C : Catalog d S p m} {K} (h : C.Holds K) (t) : X.Rat K (mark m t) :=
  ((C.fine (.inl 0)).grid _ (mark_tors _ _)).mono (h _)

lemma Holds.fix {C : Catalog d S p m} {K} (h : C.Holds K) (t) :
    (X.auto d).Defined K (mark m t) :=
  (X.auto_defined_of_le d h.le).mpr (h.grid t)

end Catalog

end SAV.Bridge
