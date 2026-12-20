module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Chorus

/-!
# Local shift
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

variable {𝕜 : Type} [RCLike 𝕜]

open Amp

lemma slide {R : Type*} [CommRing R] (a : Rˣ) (u : R) :
    diagA a * upper u = upper ((a:R) * u) * diagA a := by ext <;> simp

lemma peel (g : GL2 𝕜) :
    ∃ (a : 𝕜ˣ) (z : ℝ) (u : 𝕜) (k : rots 𝕜),
      g = diagA a * scalar (ray 𝕜 z) * upper u * k := by
  have hg : diagA (det g) * g ∈ pos 𝕜 := by
    rw [pos_iff, map_mul, det_diagA, Units.val_mul]
    exact ⟨_, rfl⟩
  obtain ⟨z,t,u,k,hk,e⟩ := exists_tri_rots hg
  refine ⟨(det g)⁻¹ * ray 𝕜 t, z-t/2, u, ⟨k,hk⟩, ?_⟩
  rw [map_mul, map_inv, mul_assoc _ (diagA _), ← (scalar_commute _ _).eq]
  simp only [mul_assoc]
  rw [tri] at e
  simp only [mul_assoc] at e
  rw [← e, inv_mul_cancel_left]

/-- A local shift identity for the action on left N-invariants
that are invariant under central squares. -/
def Side {F : Type} [NormedField F]
    (A B : Amp (GL2 F)) (s : ℝ) (x : Fˣ) : Prop :=
  ∀ ⦃f : GL2 F → ℂ⦄, Continuous f → (∀ u g, f (upper u * g) = f g) →
    (∀ z : Fˣ, IsSquare (z:F) → ∀ g, f (scalar z * g) = f g) →
    ∀ g, A.act f g = (fee s * B.act f (diagA x * g) +
      fee (-s) * B.act f (diagA x⁻¹ * g)) / 2

lemma Side.add {F : Type} [NormedField F] {A B C D : Amp (GL2 F)} {s : ℝ} {x : Fˣ}
    (h : Side A B s x) (k : Side C D s x) : Side (A+C) (B+D) s x := by
  intro f hf hu hz g
  simp only [add_act, Pi.add_apply, h hf hu hz g, k hf hu hz g]
  ring

namespace Shade
variable [MeasureSpace 𝕜] [Components 𝕜] [BorelSpace 𝕜]
  [Measure.IsAddHaarMeasure (volume (α := 𝕜))] [(Measure.haar (G := GL2 𝕜)).IsMulRightInvariant]

lemma side_core (q : Shade 𝕜) {s : ℝ} {h' h : Knob} (sh : Shifted h' h s)
    {p : rots 𝕜} (hp : q.χ p = 1) {x : 𝕜ˣ}
    (e : diagA x = diagA (ray 𝕜 s) * p) :
    Side (q.out h') (q.out h) s x := by
  intro f hf hu hz g
  have reduce (a : 𝕜ˣ) z u b :
      f (diagA a * scalar (ray 𝕜 z) * upper u * b) = f (diagA a * b) := by
    rw [← (scalar_commute _ _).eq, mul_assoc (scalar _), slide, mul_assoc (scalar _),
      hz _ (square_ray _), mul_assoc, hu]
  obtain ⟨a,z,u,k,rfl⟩ := peel g
  let g₀ := diagA a * scalar (ray 𝕜 z) * upper u
  have pe (j : Knob) (b : 𝕜ˣ) :
      (q.out j).act f (diagA b * (g₀ * k)) =
        q.χ k * (q.out j).act f (diagA a * diagA b) := by
    rw [← mul_assoc, q.act_rotate _ _ hf]
    unfold g₀
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm b a]
    simp only [act, reduce]
  have pe₀ := pe h' 1
  rw [map_one, one_mul, mul_one] at pe₀
  rw [pe₀, pe, pe]
  have e' : diagA x⁻¹ = diagA (ray 𝕜 (-s)) * (p⁻¹:rots 𝕜) := by
    have m : (p:GL2 𝕜) = diagA ((ray 𝕜 s)⁻¹ * x) := by
      rw [map_mul, map_inv, e, inv_mul_cancel_left]
    rw [ray_neg, Subgroup.coe_inv, m, ← map_inv, ← map_mul]
    rw [mul_inv_rev, inv_inv, mul_comm x⁻¹, inv_mul_cancel_left]
  rw [e, e', ← mul_assoc (diagA _), ← mul_assoc (diagA _) _ ((p⁻¹:rots 𝕜):GL2 𝕜),
    q.act_rotate _ _ hf, q.act_rotate _ _ hf, χ_inv, hp, inv_one, one_mul, one_mul]
  rw [act, q.eval h' (by fun_prop), q.show_shift sh (by fun_prop)]
  · rw [← q.eval h (by fun_prop)]
    simp only [div_eq_mul_inv, ← mul_assoc (diagA _)]
    rw [eval_right _ _ (by fun_prop), eval_add _ (by fun_prop) (by fun_prop),
      eval_left _ _ (by fun_prop), eval_left _ _ (by fun_prop)]
    simp only [act]
    ring
  · intro b z' t v
    have m (z : ℝ) (v : 𝕜) :
        f (diagA a * (tri z t v * b)) = f (diagA (a * ray 𝕜 t) * b) := by
      rw [tri, (scalar_commute _ (ray 𝕜 (z - t/2))).eq]
      simp only [← mul_assoc, ← map_mul, reduce]
    rw [m,m]

lemma side_ray (q : Shade 𝕜) {s : ℝ} {h' h : Knob} (sh : Shifted h' h s) :
    Side (q.out h') (q.out h) s (ray 𝕜 s) :=
  q.side_core sh q.χ_one (by simp)

end Shade

lemma Shifted.side_real [(Measure.haar (G := GL2 ℝ)).IsMulRightInvariant]
    {s : ℝ} {h' h : Knob} (sh : Shifted h' h s)
    {x : ℝˣ} (hx : IsSquare (x:ℝ)) (e : Real.log ‖(x:ℝ)‖ = s) :
    Side h'.real h.real s x := by
  have ex : ray ℝ s = x := by
    ext
    rw [val_real_ray, ← e, Real.exp_log (norm_pos_iff.mpr x.ne_zero),
      Real.norm_eq_abs, abs_of_nonneg hx.nonneg]
  rw [← ex]
  exact (day.side_ray sh).add (night.side_ray sh)

lemma Shifted.side_complex [(Measure.haar (G := GL2 ℂ)).IsMulRightInvariant]
    {s : ℝ} {h' h : Knob} (sh : Shifted h' h s)
    {x : ℂˣ} (e : 2 * Real.log ‖(x:ℂ)‖ = s) :
    Side h'.complex h.complex s x := by
  let u := (ray ℂ s)⁻¹ * x
  have n := norm_pos_iff.mpr x.ne_zero
  have hu : ‖(u:ℂ)‖ = 1 := by
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_ray,
      dim_complex, ← e, mul_div_cancel_left₀ _ (by norm_num), Real.exp_log n,
      inv_mul_cancel₀ n.ne']
  let p : rots ℂ := ⟨diagA u, orth_diagA _ hu, mem_pos_complex _⟩
  exact sphere.side_core (x := x) sh (sphere_χ p) (by simp [p,u,← map_mul])

lemma Side.push {F E : Type} [NormedField F] [NormedField E]
    {A B : Amp (GL2 F)} {s : ℝ} {x : Fˣ} (h : Side A B s x)
    {e : F ≃+* E} (he : Continuous e) :
    Side (A.push (GL2.map (e:F →+* E))) (B.push (GL2.map (e:F →+* E)))
      s (Units.map e.toMonoidHom x) := by
  let m := GL2.map (e:F →+* E)
  have cm := GL2.continuous_map (f := (e:F →+* E)) he
  intro f cf hu hz g
  obtain ⟨g,rfl⟩ : ∃ z, m z = g := ⟨GL2.map (e.symm:E →+* F) g, by ext <;> simp [m]⟩
  have act (C : Amp (GL2 F)) (k : GL2 F) :
      (C.push m).act f (m k) = C.act (f ∘ m) k := by
    rw [Amp.act, Amp.push_apply _ cm (by fun_prop)]
    simp only [Amp.act, Function.comp_apply, map_mul, m]
  have ed (u : Fˣ) : m (diagA u) = diagA (Units.map e.toMonoidHom u) := map_diagA _ _
  rw [act, ← map_inv, ← ed, ← ed, ← map_mul, ← map_mul, act, act]
  apply h (cf.comp cm)
  · intro u g; simp [hu]
  · intro z hs g
    simp only [Function.comp_apply, map_mul, map_scalar]
    exact hz _ (hs.map e) _

end Arch
end OAI.NumberTheory.RankCircuits.LT
