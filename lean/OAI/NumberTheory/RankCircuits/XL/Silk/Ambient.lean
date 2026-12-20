module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Problem
public import OAI.NumberTheory.RankCircuits.XL.Silk.Pair
public import OAI.NumberTheory.RankCircuits.XL.Silk.Regular
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Polynomial.Eval.Subring

/-! # Ambient extension and final reduction -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z a b t ξ η θ : F} {n : ℕ}
variable {σ : F ≃+* F} {d r : ℕ} {w : Twist}

open Polynomial

lemma fresh_of_inj {H : Type*} [Field H]
    (u : F[X] →+* H) (inj : Function.Injective u) (p : Box R) :
    Fresh (frac (air (u.comp C) R)) (u X) := by
  let φ := u.comp C
  have s : Safe (⊤ : Span F) := ⟨box_top, fun _ _ => atom_le.mp le_top⟩
  refine Fresh.sub (K := air φ ⊤) ⟨?_,?_⟩
    (((p.air_box φ).frac_le (s.air_safe φ)).mpr ((air_le φ).mpr le_top))
  · exact fun e => X_ne_zero (inj (e.trans (map_zero u).symm))
  · intro q hq e
    have h : q ∈ (mapRingHom φ).range := by
      rw [mem_map_range]
      intro i
      obtain ⟨a,_,e⟩ := (mem_air φ).mp (hq i)
      exact ⟨a,e⟩
    obtain ⟨q,rfl⟩ := h
    have rel : (evalRingHom (u X)).comp (mapRingHom φ) = u := by
      ext <;> simp [φ]
    have z : q = 0 := inj (by rw [map_zero,←rel]; exact e)
    rw [z,map_zero]

private lemma polynomial_lift (σ : F ≃+* F) (h : ξ ≠ 0) :
    ∃ τ : F[X] ≃+* F[X], (∀ a, τ (C a) = C (σ a)) ∧ τ X = C ξ * X := by
  let u := eval₂RingHom (C.comp σ.toRingHom) (C ξ * X)
  let v := eval₂RingHom (C.comp σ.symm.toRingHom) (C (σ.symm ξ⁻¹) * X)
  have vu : v.comp u = RingHom.id _ := by
    ext
    · simp [v,u]
    · simp [v,u, ← mul_assoc, ← map_mul,h]
  have uv : u.comp v = RingHom.id _ := by
    ext
    · simp [v,u]
    · simp [v,u, ← mul_assoc, ← map_mul,h]
  refine ⟨{ u with
              invFun := v
              left_inv := DFunLike.congr_fun vu
              right_inv := DFunLike.congr_fun uv },fun a => ?_,?_⟩
  · change u _ = _
    simp [u]
  · change u _ = _
    simp [u]

private lemma base_change (σ : F ≃+* F) (h : ξ ≠ 0) (p : Box R) :
    ∃ (φ : F →+* FractionRing F[X]) (t : _) (τ : FractionRing F[X] ≃+* FractionRing F[X]),
      Fresh (frac (air φ R)) t ∧ (∀ a, φ (σ a) = τ (φ a)) ∧ τ t = φ ξ * t := by
  obtain ⟨u,c,e⟩ := polynomial_lift σ h
  let ι := algebraMap F[X] (FractionRing F[X])
  refine ⟨ι.comp C,ι X,IsFractionRing.ringEquivOfRingEquiv u,
    fresh_of_inj ι (IsFractionRing.injective ..) p,?_,?_⟩
  · intro a
    simp [ι,c]
  · simp [ι,e]

variable {V : Set (AbsoluteValue F ℝ)}

lemma Sheet.surface (s : Sheet V K R m) (ne : m ≠ 0) : Surface R m where
  point := s.point
  noeth := s.noeth
  broad x hx := by
    have l := s.point
    by_cases nx : x = 0
    · exact ⟨0,l.box.zero_prime,by silk,by silk⟩
    have w : ∃ v ∈ V, v x ≠ 1 := by
      by_contra! g
      silk [s.cuts.unit_iff.mpr ⟨nx,s.cuts.le (l.pocket.le hx),g⟩]
    obtain ⟨v,hv,d⟩ := w
    have h := l.pocket.le hx
    refine ⟨_, s.cuts.center hv,
      Span.mem_inf.mpr ⟨h,(s.cuts.mem_core hv).mpr ((s.cuts.bound hv h).lt_of_ne d)⟩,
      fun leak => ?_⟩
    obtain ⟨y,hy,e⟩ := s.below v hv
    exact ((s.cuts.mem_core hv).mp (Span.mem_inf.mp (leak hy)).2).ne e

lemma Sheet.reduceRees (goal : ReesGoal (FractionRing F[X]))
    (s : Sheet V K R m) (p : Petal R m x y z d r)
    (g : Spin R m x y z d σ ξ η)
    (k : Spoke R m r θ) (h : (n : F) ∉ m)
    (mode : (η = 1 ∧ w = Twist.scalar n) ∨ (η = θ ∧ w = Twist.norm r)) :
    0 < n ∧ Unlaces R m σ n w := by
  have pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  have u : UnitAt R (n : F) := by silk [s.point,s.point.box.nat_mem n]
  obtain ⟨φ,t,τ,fresh,eqv,e⟩ := base_change σ g.unit.ne s.point.box
  refine ⟨pos, Unlaces.of_air eqv (goal ((s.surface p.ne).map φ) (p.map φ)
    (g.map φ eqv) (k.map φ) fresh e pos ?_ ?_)⟩
  · simpa using u.air_unit φ
  · rcases mode with ⟨rfl,e'⟩|⟨rfl,e'⟩
    · exact .inl ⟨map_one _,e'⟩
    · exact .inr ⟨rfl,e'⟩

theorem mic_of_rees (goal : ReesGoal (FractionRing F[X])) : MicAPI F where
  regular := Sheet.regular
  scalar s p g spoke h := by
    obtain ⟨_,k⟩ := spoke
    obtain ⟨pos,u⟩ := s.reduceRees goal p g k h (.inl ⟨rfl,rfl⟩)
    exact s.cartier_scalar pos (fun _ => g.maps s.point.pocket.le) u
  norm s p g k h := by
    obtain ⟨pos,u⟩ := s.reduceRees goal p g k h (.inr ⟨rfl,rfl⟩)
    exact s.cartier_norm pos (fun _ => g.maps s.point.pocket.le) u

end OAI.NumberTheory.RankCircuits.XL.Silk
