module

public import OAI.NumberTheory.ShaAV.Twist.Class

/-!
# Transport of unbounded periods

Unboundedness is stable under a fixed finite extension of the base and descends
to one of the factors in a decomposition up to isogeny.
-/

@[expose] public section
noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness Module

variable {F K : Amb} {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
variable {A : GAction F X} {B : GAction F Y} {C : GAction F Z}

/-- Base change decreases the period by at most the (absolute) degree.
Indeed a suitable multiple of the twist has a point after base change, so use
its orbit. -/
lemma Twist.period_le_rest [NumberField K] (T : Twist A) (h : F ≤ K) :
    T.period ≤ (T.rest h).period * finrank ℚ K := by
  let n := (T.rest h).period
  have hn : 0 < n := (T.rest h).period_pos
  obtain ⟨x, hx⟩ := ((T.rest h).period_dvd_iff (n := n)).mp (dvd_refl _)
  have hd : (T.scale n).Defined K (-x) := by
    intro g hg
    have e : n • T.coc g = A.act g x - x := hx ⟨g.val, hg⟩
    rw [Twist.act_apply, Twist.scale_coc, natCast_zsmul, e, A.act_neg]
    abel
  have hle := T.period_le_scale (n := n) (by positivity)
  rw [Int.natAbs_natCast] at hle
  exact hle.trans (Nat.mul_le_mul_left _ ((T.scale n).period_le_finrank hd))

namespace GAction

lemma not_unbounded_iff :
    ¬ A.Unbounded ↔ ∃ m : ℕ, 0 < m ∧ ∀ T : Twist A, T.period ∣ m := by
  constructor
  · intro h
    unfold Unbounded at h
    push Not at h
    obtain ⟨n, hn⟩ := h
    exact ⟨n.factorial, Nat.factorial_pos _, fun T => Nat.dvd_factorial T.period_pos (hn T).le⟩
  · rintro ⟨m, hm, h⟩ u
    obtain ⟨T, hT⟩ := u (m+1)
    exact (Nat.not_succ_le_self m) (hT.trans (Nat.le_of_dvd hm (h T)))

lemma equivariant_symm (f : X ≃+ Y)
    (hf : ∀ σ x, f (A.act σ x) = B.act σ (f x)) (σ y) :
    f.symm (B.act σ y) = A.act σ (f.symm y) :=
  f.injective (by rw [hf, f.apply_symm_apply, f.apply_symm_apply])

namespace Unbounded

lemma infinite (u : A.Unbounded) : Infinite X := by
  by_contra! h
  obtain ⟨T, hT⟩ := u (Nat.card X + 1)
  have hf := T.smooth_zero.finite_orbit F
  have hle := hT.trans (T.period_le_orbit hf)
  exact (Nat.not_succ_le_self _) (hle.trans (Set.ncard_le_card _))

lemma extend [NumberField K] (u : A.Unbounded) (h : F ≤ K) : (A.rest h).Unbounded := by
  intro n
  obtain ⟨T, hT⟩ := u (n * finrank ℚ K)
  exact ⟨T.rest h, le_of_mul_le_mul_right (hT.trans (T.period_le_rest h)) finrank_pos⟩

/-- Passage to one of two factors using equivariant maps in both directions. -/
lemma via_two (u : A.Unbounded)
    (f : X →+ Y) (f' : Y →+ X) (g : X →+ Z) (g' : Z →+ X)
    (hf : ∀ σ x, f (A.act σ x) = B.act σ (f x))
    (hf' : ∀ σ y, f' (B.act σ y) = A.act σ (f' y))
    (hg : ∀ σ x, g (A.act σ x) = C.act σ (g x))
    (hg' : ∀ σ z, g' (C.act σ z) = A.act σ (g' z))
    (n : ℕ) (pos : 0 < n) (h : ∀ x, f' (f x) + g' (g x) = n • x) :
    B.Unbounded ∨ C.Unbounded := by
  by_contra! hBC
  obtain ⟨b, hb, hB⟩ := not_unbounded_iff.mp hBC.1
  obtain ⟨c, hc, hC⟩ := not_unbounded_iff.mp hBC.2
  apply not_unbounded_iff.mpr _ u
  refine ⟨b*c*n, by positivity, fun T => ?_⟩
  obtain ⟨y, hy⟩ := ((T.map B f hf).period_dvd_iff (n := b*c)).mp (dvd_mul_of_dvd_left (hB _) _)
  obtain ⟨z, hz⟩ := ((T.map C g hg).period_dvd_iff (n := b*c)).mp (dvd_mul_of_dvd_right (hC _) _)
  simp only [Twist.map_coc] at hy hz
  refine T.period_dvd_iff.mpr ⟨f' y + g' z, fun σ => ?_⟩
  rw [mul_smul, ← h, smul_add, ← map_nsmul f', ← map_nsmul g', hy, hz,
    map_sub, map_sub, hf', hg', A.act_add]
  abel

lemma via_iso (u : A.Unbounded) (f : X ≃+ Y)
    (hf : ∀ σ x, f (A.act σ x) = B.act σ (f x)) : B.Unbounded := by
  have hs := equivariant_symm f hf
  exact or_self_iff.mp (u.via_two f f.symm f f.symm hf hs hf hs 2 (by decide)
    (fun x => by simp [two_smul]))

end Unbounded

end GAction
end SAV
