module

public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Puiseux series

The Puiseux field is the direct limit of Laurent series fields under power
substitution. Representatives are Laurent series with a positive denominator.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

open LaurentSeries

private structure Index where
  e : ℕ+

private instance : Preorder Index where
  le a b := a.e ∣ b.e
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans

private instance : IsDirectedOrder Index where
  directed a b := ⟨⟨a.e * b.e⟩, dvd_mul_right .., dvd_mul_left ..⟩

private instance : Nonempty Index := ⟨⟨1⟩⟩

variable (k : Type*) [Field k]

private abbrev T (_ : Index) := k⸨X⸩

private def step (i j : Index) (h : i ≤ j) : T k i →+* T k j :=
  (expand (show i.e ∣ j.e from h).choose).toRingHom

private lemma step_apply {i j : Index} {d : ℕ+} (hj : j.e = i.e * d)
    (h : i ≤ j) (x : T k i) :
    step k i j h x = expand d x := by
  have h' : i.e ∣ j.e := h
  have : h'.choose = d := mul_left_cancel (h'.choose_spec.symm.trans hj)
  exact congrArg (fun e => expand e x) this

private instance : DirectedSystem (T k) (fun i j h => step k i j h) where
  map_self i x := (step_apply k (mul_one i.e).symm le_rfl x).trans (expand_one x)
  map_map k' j i h g x := by
    obtain ⟨d, hj⟩ := show i.e ∣ j.e from h
    obtain ⟨e, hk⟩ := show j.e ∣ k'.e from g
    rw [step_apply k hj, step_apply k hk, step_apply k (d := e * d), expand_mul]
    rw [hk,hj,mul_assoc,mul_comm e]

public section

/-- Field of Puiseux series. -/
def Series := DirectLimit (T k) (step k)

@[implicit_reducible] def seriesField : Field (Series k) := by unfold Series; infer_instance

instance : Field (Series k) := seriesField k

namespace Series

variable {k}

def send (e : ℕ+) : k⸨X⸩ →+* Series k :=
  DirectLimit.Ring.of (T k) (step k) ⟨e⟩

/-- Passage to a higher floor. -/
lemma send_expand (e d : ℕ+) (x : k⸨X⸩) :
    send (e * d) (expand d x) = send e x := by
  have h : (⟨e⟩ : Index) ≤ ⟨e * d⟩ := dvd_mul_right ..
  rw [← step_apply k rfl h]
  exact DirectLimit.Ring.of_f (G := T k) (f := step k) h x

@[elab_as_elim, cases_eliminator]
lemma induction {p : Series k → Prop} (of : ∀ e x, p (send e x)) (x : Series k) : p x :=
  DirectLimit.induction (C := p) (step k) (fun i => of i.e) x

/-- Gluing compatible field maps. -/
def lift {R : Type*} [CommRing R] (g : ℕ+ → k⸨X⸩ →+* R)
    (h : ∀ e d x, g (e * d) (expand d x) = g e x) : Series k →+* R :=
  DirectLimit.Ring.lift (T k) (step k) R (fun i => g i.e) (by
    intro i j hij x
    obtain ⟨d,hj⟩ := show i.e ∣ j.e from hij
    rw [step_apply k hj, hj]
    exact h _ _ _)

lemma lift_send {R : Type*} [CommRing R] (g : ℕ+ → k⸨X⸩ →+* R)
    (h : ∀ e d x, g (e * d) (expand d x) = g e x)
    (e : ℕ+) (x : k⸨X⸩) :
    lift g h (send e x) = g e x := by rfl

lemma send_eq (e d : ℕ+) (x y : k⸨X⸩) :
    send e x = send d y ↔ expand d x = expand e y := by
  rw [← send_expand e d, ← send_expand d e y, mul_comm d e, (send (k := k) (e*d)).injective.eq_iff]

instance : Algebra k⸨X⸩ (Series k) := (send 1).toAlgebra

lemma send_one_eq :
    (send 1 : k⸨X⸩ →+* Series k) = algebraMap k⸨X⸩ (Series k) := rfl

lemma send_base (e : ℕ+) (x : k⸨X⸩) :
    send e (expand e x) = send 1 x := by simpa using send_expand 1 e x

lemma range_mono {e d : ℕ+} (h : e ∣ d) :
    (send (k := k) e).range ≤ (send d).range := by
  obtain ⟨d,rfl⟩ := h
  rintro _ ⟨x,rfl⟩
  exact ⟨_, send_expand e d x⟩

lemma exists_denominator (s : Set (Series k)) (hs : s.Finite) :
    ∃ e, s ⊆ (send (k := k) e).range := by
  have ex (x : Series k) : ∃ i : Index, x ∈ (send i.e).range := by
    cases x with | of e x => exact ⟨⟨e⟩, x, rfl⟩
  choose i hi using ex
  obtain ⟨j,hj⟩ := (hs.image i).bddAbove
  exact ⟨j.e, fun x hx => range_mono (show i x ≤ j from hj ⟨x,hx,rfl⟩) (hi x)⟩

variable {k' : Type*} {k'' : Type*} [Field k'] [Field k'']

/-- Apply to coefficients. -/
def map (σ : k →+* k') : Series k →+* Series k' :=
  lift (fun e => (send e).comp (mapHom σ)) (by
    intro e d x; rw [RingHom.comp_apply, mapHom_expand, send_expand]; rfl)

lemma map_send (σ : k →+* k') (e : ℕ+) (x : k⸨X⸩) :
    map σ (send e x) = send e (mapHom σ x) :=
  lift_send _ _ _ _

lemma map_id (x : Series k) : map (.id k) x = x := by
  cases x; rw [map_send, mapHom_id]

lemma map_comp (σ : k →+* k') (τ : k' →+* k'') (x : Series k) :
    map (τ.comp σ) x = map τ (map σ x) := by
  cases x; rw [map_send, mapHom_comp, map_send, map_send]

/-- Formal variable at denominator e. -/
@[expose] def var (k : Type*) [Field k] (e : ℕ+) : Series k := send e (HahnSeries.single 1 1)

lemma var_pow (e d : ℕ+) : (var k (e * d)) ^ (d : ℕ) = var k e := by
  rw [var, ← map_pow, HahnSeries.single_pow, var]
  refine Eq.trans ?_ (send_expand e d _)
  simp [expand_single]

lemma var_pow_base (e : ℕ+) : (var k e) ^ (e : ℕ) = var k 1 := by
  simpa using var_pow (k := k) 1 e

lemma map_var (σ : k →+* k') (e : ℕ+) : map σ (var k e) = var k' e := by
  simp [var, map_send, mapHom_single]

lemma var_ne_zero (e : ℕ+) : var k e ≠ 0 :=
  ((isUnit_single_one (R := k) 1).map (send e)).ne_zero

/-- Inclusion as constant Puiseux series. -/
@[expose] def const (k : Type*) [Field k] : k →+* Series k :=
  (send 1).comp HahnSeries.C

lemma send_C (e : ℕ+) (x : k) : send e (HahnSeries.C x) = const k x := by
  calc
    _ = send e (expand e (HahnSeries.C x)) := by rw [expand_C]
    _ = _ := send_base _ _

lemma map_const (σ : k →+* k') (x : k) : map σ (const k x) = const k' (σ x) := by
  unfold const; rw [RingHom.comp_apply, map_send, mapHom_C, RingHom.comp_apply]

end Series
end
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux
