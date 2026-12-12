module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Closure
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Inertia on Puiseux series

Over algebraically closed coefficients of characteristic zero, compatible systems
of roots of unity describe the full Galois group over the Laurent series field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

open Series LaurentSeries

abbrev Inertia (k : Type*) [Field k] := Series k ≃ₐ[k⸨X⸩] Series k

namespace Inertia

variable {k : Type*} [Field k] {σ τ : Inertia k}

def Acts (σ : Inertia k) (e : ℕ+) (u : kˣ) : Prop :=
  σ (var k e) = const k u * var k e

variable {e : ℕ+} {u v : kˣ}

lemma Acts.lower {d : ℕ+} (h : σ.Acts (e * d) u) :
    σ.Acts e (u ^ (d : ℕ)) := by
  unfold Acts
  rw [← var_pow e d, map_pow, h, mul_pow, ← map_pow, Units.val_pow_eq_pow_val]

lemma Acts.unique (h : σ.Acts e u) (g : σ.Acts e v) : u = v :=
  Units.ext ((const k).injective (mul_right_cancel₀ (var_ne_zero e) (h.symm.trans g)))

lemma send_one (σ : Inertia k) (x : k⸨X⸩) :
    σ (send 1 x) = send 1 x := σ.commutes x

lemma fixes_const (σ : Inertia k) (x : k) : σ (const k x) = const k x :=
  send_one _ _

lemma acts_one (σ : Inertia k) : σ.Acts 1 1 := by
  simp [Acts, var, send_one]

lemma Acts.pow_eq_one (h : σ.Acts e u) : u ^ (e : ℕ) = 1 :=
  (Acts.lower (e := 1) (d := e) (one_mul e |>.symm ▸ h)).unique (acts_one σ)

lemma Acts.mul (h : σ.Acts e u) (g : τ.Acts e v) :
    Acts (σ * τ) e (u * v) := by
  unfold Acts
  rw [AlgEquiv.mul_apply, g, map_mul, fixes_const, h,
    Units.val_mul, map_mul, ← mul_assoc, mul_comm (const k (v : k))]

lemma Acts.pow (h : σ.Acts e u) (n : ℕ) : Acts (σ ^ n) e (u ^ n) := by
  induction n with
  | zero => simp [Acts]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma Acts.agree (h : σ.Acts e u) (g : τ.Acts e u) (x : k⸨X⸩) :
    σ (send e x) = τ (send e x) :=
  ext_send (p := σ.toRingEquiv.toRingHom) (q := τ.toRingEquiv.toRingHom)
    (fun _ => (send_one _ _).trans (send_one _ _).symm)
    (h.trans g.symm) x

structure Coherent (z : ℕ+ → kˣ) : Prop where
  one : z 1 = 1
  compat : ∀ e d, z (e * d) ^ (d : ℕ) = z e

/-- A compatible system of roots of unity acts on Puiseux series. -/
lemma Coherent.exists_inertia {z : ℕ+ → kˣ} (h : Coherent z) :
    ∃ σ : Inertia k, (∀ e, σ.Acts e (z e)) ∧
      ∀ e x, σ (send e x) = send e (rescale (z e) x) := by
  let f : Series k →+* Series k :=
    lift (fun e => (send e).comp (rescale (z e)).toRingHom)
      (fun e d x => by
        change send _ (rescale _ (expand _ _)) = _
        rw [rescale_expand, h.compat, send_expand]
        rfl)
  have eq (e : ℕ+) (x : k⸨X⸩) : f (send e x) = send e (rescale (z e) x) := by
    dsimp only [f]; rw [lift_send]; rfl
  let g : Series k →ₐ[k⸨X⸩] Series k :=
    { f with
      commutes' := fun x => by
        change f (send 1 _) = _
        rw [eq, h.one, rescale_one]; rfl }
  refine ⟨AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g), fun e => ?_, eq⟩
  unfold Acts var
  change f _ = _
  rw [eq, rescale_single, zpow_one, mul_one, ← send_C e, ← map_mul]
  simp [HahnSeries.C, HahnSeries.single_mul_single]

def Generator (σ : Inertia k) : Prop :=
  ∀ e, ∃ u : kˣ, σ.Acts e u ∧ IsPrimitiveRoot (u : k) (e : ℕ)

lemma Generator.power (hg : σ.Generator) (τ : Inertia k) (e : ℕ+) :
    ∃ n : ℕ, ∃ u : kˣ, Acts (σ ^ n) e u ∧ τ.Acts e u := by
  obtain ⟨u, h, prim⟩ := hg e
  have root : (τ (var k e) / var k e) ^ (e : ℕ) = 1 := by
    rw [div_pow, ← map_pow, var_pow_base]
    exact (div_eq_one_iff_eq (var_ne_zero 1)).mpr (send_one τ _)
  obtain ⟨n,-,hn⟩ := (prim.map_of_injective (const k).injective).eq_pow_of_pow_eq_one root
  refine ⟨n, u ^ n, h.pow n, ?_⟩
  rw [← map_pow] at hn
  unfold Acts
  rw [Units.val_pow_eq_pow_val, hn, div_mul_cancel₀ _ (var_ne_zero _)]

lemma Generator.approx (hg : σ.Generator) (τ : Inertia k) (s : Set (Series k)) (hs : s.Finite) :
    ∃ n : ℕ, ∀ x ∈ s, (σ ^ n) x = τ x := by
  obtain ⟨e,h⟩ := Series.exists_denominator _ hs
  obtain ⟨n,_,p,q⟩ := hg.power τ e
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨x,rfl⟩ := h hx
  exact p.agree q x

lemma ext {z : ℕ+ → kˣ} (hs : ∀ e, σ.Acts e (z e)) (ht : ∀ e, τ.Acts e (z e)) :
    σ = τ := by
  refine AlgEquiv.ext fun x => ?_
  cases x with | of e x => exact (hs e).agree (ht e) x

lemma coherent {z : ℕ+ → kˣ} (h : ∀ e, σ.Acts e (z e)) : Coherent z where
  one := (h 1).unique (acts_one σ)
  compat e d := (h (e*d)).lower.unique (h e)

lemma Generator.all (hg : σ.Generator) (τ : Inertia k) :
    ∃ z : ℕ+ → kˣ, Coherent z ∧ (∀ e, τ.Acts e (z e)) ∧
      ∀ e x, τ (send e x) = send e (rescale (z e) x) := by
  have ex e : ∃ u, τ.Acts e u := by
    obtain ⟨_,u,_,h⟩ := hg.power τ e
    exact ⟨u,h⟩
  choose z hz using ex
  obtain ⟨τ',hz',h⟩ := (coherent hz).exists_inertia
  rw [ext hz' hz] at h
  exact ⟨z, coherent hz, hz, h⟩

lemma Generator.rescale (hg : σ.Generator) (h : τ.Acts e u) (x : k⸨X⸩) :
    τ (send e x) = send e (rescale u x) := by
  obtain ⟨z, -, hz, tz⟩ := hg.all τ
  rw [h.unique (hz e)]
  exact tz e x

lemma Generator.pow_fixed_iff (hg : σ.Generator) (e : ℕ+) (x : Series k) :
    (σ ^ (e : ℕ)) x = x ↔ ∃ y, send e y = x := by
  constructor
  · obtain ⟨d, y, rfl⟩ : ∃ d y, send (e * d) y = x := by
      cases x with | of d x => exact ⟨d, expand e x, by rw [mul_comm, send_expand]⟩
    obtain ⟨u, hu, pu⟩ := hg d
    obtain ⟨v, hv, -⟩ := hg (e * d)
    have hvu : v ^ (e : ℕ) = u := by
      rw [mul_comm] at hv
      exact hv.lower.unique hu
    rw [hg.rescale (hv.pow _), hvu, (send (k := k) (e*d)).injective.eq_iff]
    intro h
    have : y ∈ Set.range (expand d) := by
      refine (mem_range_expand d).mpr fun i hi => ?_
      by_contra hy
      apply hi
      have t : (u ^ i : kˣ) = 1 := by
        refine Units.ext (mul_right_cancel₀ hy ?_)
        rw [← coeff_rescale, h, Units.val_one, one_mul]
      exact ((IsPrimitiveRoot.coe_units_iff.mp pu).zpow_eq_one_iff_dvd i).mp t
    obtain ⟨w,rfl⟩ := this
    exact ⟨w, (send_expand ..).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨u, hu, -⟩ := hg e
    rw [hg.rescale (hu.pow _), hu.pow_eq_one, rescale_one]

lemma Generator.fixed_iff (hg : σ.Generator) (x : Series k) :
    σ x = x ↔ ∃ y, send 1 y = x := by simpa using hg.pow_fixed_iff 1 x

lemma Generator.all_pow_fixed (hg : σ.Generator) (e : ℕ+) (x : Series k) :
    (σ ^ (e : ℕ)) x = x ↔ ∀ τ : Inertia k, (τ ^ (e : ℕ)) x = x := by
  refine ⟨fun h τ => ?_, fun h => h σ⟩
  obtain ⟨y,rfl⟩ := (hg.pow_fixed_iff ..).mp h
  obtain ⟨_, -, ht, -⟩ := hg.all τ
  rw [hg.rescale ((ht _).pow _), (ht _).pow_eq_one, rescale_one]

lemma natural {K : Type*} [Field K] (f : k →+* K)
    {τ : Inertia K} {v : Kˣ} (h : σ.Acts e u) (g : τ.Acts e v)
    (p : f u = v) (x : k⸨X⸩) :
    map f (σ (send e x)) = τ (map f (send e x)) := by
  refine Series.ext_send (p := (map f).comp σ.toRingEquiv.toRingHom)
    (q := τ.toRingEquiv.toRingHom.comp (map f)) ?_ ?_ x
  · intro y
    change map f (σ _) = τ (map f _)
    rw [send_one, map_send, send_one]
  · change map f (σ _) = τ (map f _)
    rw [h, map_mul, Series.map_const, map_var, g, p]

end Inertia
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux
