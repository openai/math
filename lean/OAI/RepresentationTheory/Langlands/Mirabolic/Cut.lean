module

public import OAI.RepresentationTheory.Langlands.Mirabolic.Pieces

/-!
# Row cuts

For column representations any row test Φ acts: on fibers, by
multiplication by Φ. Computed by character expansion on compact sets.
-/

noncomputable section

open Filter Set Topology

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands

/-! ## Algebraic interpolation -/

section

variable {X : Type*} [TopologicalSpace X] (A : Subalgebra ℂ (X → ℂ))
    (lc : ∀ f ∈ A, IsLocallyConstant f)
    (sep : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)

include lc sep

lemma peak {x : X} {K : Set X} (hK : IsCompact K) (hx : x ∉ K) :
    ∃ p ∈ A, p x = 1 ∧ ∀ y ∈ K, p y = 0 := by
  refine hK.induction_on (p := fun S => ∃ p ∈ A, p x = 1 ∧ ∀ y ∈ S, p y = 0)
    ⟨1, one_mem _, rfl, by simp⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨p,hp,hx,g⟩
    exact ⟨p,hp,hx,fun y hy => g _ (h hy)⟩
  · rintro _ _ ⟨p,hp,px,g⟩ ⟨q,hq,qx,h⟩
    refine ⟨_,mul_mem hp hq, by simp [px,qx], ?_⟩
    rintro y (hy|hy)
    · simp [g y hy]
    · simp [h y hy]
  · intro y hy
    obtain ⟨f,hf,e⟩ := sep x y (by rintro rfl; contradiction)
    let p := (f x - f y)⁻¹ • (f - f y • (1 : X → ℂ))
    have hp : p ∈ A := A.smul_mem (A.sub_mem hf (A.smul_mem A.one_mem _)) _
    have px : p x = 1 := by simp [p, sub_ne_zero.mpr e]
    have py : p y = 0 := by simp [p]
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((lc _ hp {0}).mem_nhds py), p,hp,px,fun _ h => h⟩

lemma interpolate {K : Set X} (hK : IsCompact K) {f : X → ℂ} (hf : IsLocallyConstant f) :
    ∃ q ∈ A, EqOn q f K := by
  suffices ∃ p ∈ A, ∃ q ∈ A, EqOn q (p*f) K ∧ ∀ x ∈ K, p x = 1 by
    obtain ⟨p,-,q,hq,g,h⟩ := this
    exact ⟨q, hq, fun x hx => by rw [g hx, Pi.mul_apply, h x hx, one_mul]⟩
  refine hK.induction_on (p := fun S => ∃ p ∈ A, ∃ q ∈ A, EqOn q (p*f) K ∧ ∀ x ∈ S, p x = 1)
    ⟨0,A.zero_mem,0,A.zero_mem,by simp [EqOn], by simp⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨p,hp,q,hq,g,e⟩
    exact ⟨p,hp,q,hq,g,fun x hx => e _ (h hx)⟩
  · rintro _ _ ⟨p,hp,q,hq,g,e⟩ ⟨p',hp',q',hq',g',e'⟩
    have hn := A.sub_mem A.one_mem hp
    refine ⟨_, A.add_mem hp (A.mul_mem hn hp'), _, A.add_mem hq (A.mul_mem hn hq'), ?_, ?_⟩
    · intro x hx
      simp only [Pi.add_apply, Pi.mul_apply, g hx, g' hx]
      ring
    · rintro x (hx|hx)
      · simp [e x hx]
      · simp [e' x hx]
  · intro x _
    obtain ⟨p,hp,px,h⟩ := peak A lc sep (x := x) (hK.diff (hf {f x})) (fun hx => hx.2 rfl)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds ((lc _ hp {1}).mem_nhds px), p,hp,
      f x • p, A.smul_mem hp _, ?_, fun _ e => e⟩
    intro y hy
    by_cases he : f y = f x
    · simp [he,mul_comm]
    · simp [h y ⟨hy,he⟩]

end

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {m : ℕ} {ψ : AddCharacter K}

lemma wave_interpolate (hψ : ψ ≠ 1) {C : Set (Row m K)} (hc : IsCompact C)
    (φ : tests m K) :
    ∃ (s : Finset (Col m K)) (c : Col m K → ℂ),
      ∀ r ∈ C, φ.val r = ∑ x ∈ s, c x * wave ψ x r := by
  let S := Submodule.span ℂ (range (wave (m := m) ψ))
  have one : 1 ∈ S := Submodule.subset_span ⟨1, funext (wave_one ψ)⟩
  have mul : S * S ≤ S := by
    unfold S
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    exact ⟨_,funext (wave_mul ψ x y)⟩
  have lc : ∀ f ∈ S, IsLocallyConstant f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | zero => exact IsLocallyConstant.zero
    | add _ _ _ _ h g => exact h.add g
    | smul c _ _ h => exact h.comp (c • ·)
    | mem _ h =>
      obtain ⟨x,rfl⟩ := h
      exact wave_lc ψ x
  have sep : ∀ x y, x ≠ y → ∃ f ∈ S, f x ≠ f y := by
    intro x y h
    obtain ⟨a,ha⟩ := wave_sep hψ h
    exact ⟨_, Submodule.subset_span ⟨a,rfl⟩, ha⟩
  let A := S.toSubalgebra one fun _ _ h g => mul (Submodule.mul_mem_mul h g)
  obtain ⟨q,hq,e⟩ := interpolate A lc sep hc (tests_lc φ)
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (show q ∈ S from hq)
  refine ⟨c.support,c,fun r hr => ?_⟩
  rw [← e hr, Finsupp.sum, Finset.sum_apply]
  rfl

variable (π : SmRep (Col m K))

def CutSpec (ψ : AddCharacter K) (φ : tests m K) (v w : π) : Prop :=
  ∀ r L, Sees π ψ r L → L w = φ.val r * L v

omit [LocalFld K] [IsUltrametricDist K] in
lemma cut_sum {ι : Type} {φ : tests m K} {v : π}
    {s : Finset ι} {c : ι → ℂ} {x : ι → Col m K}
    (h : ∀ r ∈ spectrum π ψ v, φ.val r = ∑ i ∈ s, c i * wave ψ (x i) r) :
    CutSpec π ψ φ v (∑ i ∈ s, c i • π.ρ (x i) v) := by
  intro r L hL
  unfold Sees at hL
  simp only [map_sum, map_smul, hL, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
  by_cases hv : L v = 0
  · rw [hv, mul_zero, mul_zero]
  rw [h r ⟨L,hL,hv⟩]

lemma cut_exists (hψ : ψ ≠ 1) (φ : tests m K) (v : π) : ∃ w, CutSpec π ψ φ v w := by
  obtain ⟨_,hc,h⟩ := compact_spectrum π hψ v
  obtain ⟨s,c,e⟩ := wave_interpolate hψ hc φ
  exact ⟨_, cut_sum π fun r hr => e _ (h hr)⟩

variable (hψ : ψ ≠ 1)

/-- The cut operator by a row test. -/
public def cut : tests m K →ₗ[ℂ] π →ₗ[ℂ] π :=
  let f φ v := (cut_exists π hψ φ v).choose
  have hf φ v : CutSpec π ψ φ v (f φ v) := (cut_exists π hψ φ v).choose_spec
  let a (φ) : π →ₗ[ℂ] π := {
    toFun := f φ
    map_add' := fun v w => seen_ext π hψ fun r L h => by
      rw [map_add, hf _ _ _ _ h, hf _ _ _ _ h, hf _ _ _ _ h, map_add, mul_add]
    map_smul' := fun c v => seen_ext π hψ fun r L h => by
      rw [map_smul, hf _ _ _ _ h, hf _ _ _ _ h, map_smul, RingHom.id_apply, mul_smul_comm]
  }
  {
    toFun := a
    map_add' := fun φ η => LinearMap.ext fun v => seen_ext π hψ fun r L h => by
      change L (f _ _) = L (f _ _ + f _ _)
      rw [map_add, hf _ _ _ _ h, hf _ _ _ _ h, hf _ _ _ _ h, ← add_mul]
      rfl
    map_smul' := fun c φ => LinearMap.ext fun v => seen_ext π hψ fun r L h => by
      change L (f _ _) = L (c • f _ _)
      rw [map_smul, hf _ _ _ _ h, hf _ _ _ _ h, ← smul_mul_assoc]
      rfl
  }

lemma cut_spec (φ : tests m K) (v : π) : CutSpec π ψ φ v (cut π hψ φ v) := by
  unfold cut
  exact (cut_exists π hψ φ v).choose_spec

lemma cut_unique {φ} {v w : π} (h : CutSpec π ψ φ v w) : cut π hψ φ v = w :=
  seen_ext π hψ fun _ _ hL => (cut_spec π hψ _ _ _ _ hL).trans (h _ _ hL).symm

public section

lemma cut_seen (φ : tests m K) (v : π) {r L} (h : Sees π ψ r L) :
    L (cut π hψ φ v) = φ.val r * L v := cut_spec π hψ φ v r L h

lemma cut_identity (v : π) : ∃ φ, cut π hψ φ v = v := by
  obtain ⟨_,hc,h⟩ := compact_spectrum π hψ v
  obtain ⟨s,hs,ho,hs'⟩ := clopen_cover hc
  refine ⟨testUnit hs ho.isOpen, cut_unique π hψ fun r L hL => ?_⟩
  by_cases hv : L v = 0
  · rw [hv,mul_zero]
  simp [testUnit, hs' (h ⟨L,hL,hv⟩)]

lemma cut_wave (φ : tests m K) (x : Col m K) (v : π) :
    cut π hψ φ (π.ρ x v) =
      cut π hψ (testMul _ (wave_lc ψ x) φ) v :=
  seen_ext π hψ fun r L h => by rw [cut_seen π hψ _ _ h, cut_seen π hψ _ _ h,
    h, testMul_apply, ← mul_assoc, mul_comm (φ.val _)]

lemma cut_adjoint (τ : SmRep (Col m K)) (B : π →ₗ[ℂ] τ →ₗ[ℂ] ℂ)
    (h : ∀ x v w, B (π.ρ x v) (τ.ρ x w) = B v w)
    (φ : tests m K) (v : π) (w : τ) :
    B (cut π hψ φ v) w = B v (cut τ (inv_ne_one.mpr hψ) φ w) := by
  obtain ⟨_,hc,hv⟩ := compact_spectrum π hψ v
  obtain ⟨_,hd,hw⟩ := compact_spectrum τ (inv_ne_one.mpr hψ) w
  obtain ⟨s,c,e⟩ := wave_interpolate hψ (hc.union hd) φ
  have h₁ : cut π hψ φ v = ∑ x ∈ s, c x • π.ρ x v :=
    cut_unique _ _ (cut_sum _ fun r hr => e r (.inl (hv hr)))
  have h₂ : cut τ (inv_ne_one.mpr hψ) φ w = ∑ x ∈ s, c x • τ.ρ x⁻¹ w :=
    cut_unique _ _ (cut_sum _ fun r hr => by simp only [e r (.inr (hw hr)), wave_inverse])
  rw [h₁,h₂,map_sum,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul,map_smul,LinearMap.smul_apply, ← h x v, ← τ.ρ_mul,mul_inv_cancel,τ.ρ_one]

open scoped Matrix
open Multiplicative

omit [LocalFld K] [IsUltrametricDist K] in
lemma sees_move (g : MGL m K) (A : π →ₗ[ℂ] π)
    (ha : ∀ x v, A (π.ρ x v) = π.ρ (ofAdd (g.val *ᵥ x.toAdd)) (A v))
    {r L} (h : Sees π ψ r L) :
    Sees π ψ (act r g) (L.comp A) := by
  intro x v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ha, h, wave, wave, act, toAdd_ofAdd,
    Matrix.dotProduct_mulVec]

lemma cut_move (g : MGL m K) (A : π →ₗ[ℂ] π)
    (ha : ∀ x v, A (π.ρ x v) = π.ρ (ofAdd (g.val *ᵥ x.toAdd)) (A v))
    (φ : tests m K) (v : π) :
    cut π hψ (move g φ) (A v) = A (cut π hψ φ v) :=
  cut_unique π hψ fun _ _ h => cut_seen π hψ φ v (sees_move π g A ha h)

end
end OAI.RepresentationTheory.Langlands.Mirabolic
