module

public import OAI.RepresentationTheory.Langlands.SCusp.Detector.Probe
public import OAI.NumberTheory.Langlands.AddCharacter
import OAI.RepresentationTheory.Langlands.SCusp.EllipticTest
import OAI.NumberTheory.Langlands.MGL.Congruence
import OAI.NumberTheory.Langlands.LocalIwasawa
import OAI.NumberTheory.Langlands.Decompose
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.AddCharacter.ScaleUltra
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Auxiliary detecting characters and cuspidal representations

Apply `Probe` with characters obtained from elliptic linear forms (`EllipticTest`).
-/

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open Filter _root_.Topology
open MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) K

private theorem bounded_test (ψ : AddCharacter K) (hψ : ψ ≠ 1) (n : ℕ) :
    ∃ L : Matrix (Fin n) (Fin n) K →ₗ[K] K, L 1 = 0 ∧
      ∀ a b (h : a+b=n), 0 < a → 0 < b → ∀ k ∈ maxK n K, ∃ i j,
        (Blocks.bin a b h).idx i < (Blocks.bin a b h).idx j ∧
        ∃ x : K, ‖x‖ ≤ 1 ∧ ψ (L ((k⁻¹).val * Matrix.single i j x * k.val)) ≠ 1 := by
  obtain ⟨L, h1, hh⟩ := exists_elliptic_test K n
  have hc := L.continuous_of_finiteDimensional
  obtain ⟨t, ht⟩ : ∃ t, ψ t ≠ 1 := by
    by_contra! hh
    exact hψ (AddCharacter.ext hh)
  have event : ∀ᶠ c in 𝓝 (0 : K), ∀ a b : Fin n, ∀ h : a.1+b.1=n,
      ∀ k ∈ maxK n K, ∃ i j,
        (Blocks.bin a b h).idx i < (Blocks.bin a b h).idx j ∧
        ∃ x : K, ‖c * x‖ < 1 ∧ ψ (L ((k⁻¹).val * Matrix.single i j x * k.val)) ≠ 1 := by
    simp only [eventually_all]
    intro a b h
    apply (isCompact_maxK n K).eventually_forall_of_forall_eventually
    intro k _
    obtain ⟨i, j, hij, x, he⟩ := hh a b h (by omega) (by omega) k t
    have h₁ : ∀ᶠ p in 𝓝 ((0 : K), k), ‖p.1 * x‖ < 1 :=
      ((continuous_fst.mul continuous_const).norm.continuousAt).eventually
        (gt_mem_nhds (by simp))
    let f (p : K × MGL n K) := ψ (L ((p.2⁻¹).val * Matrix.single i j x * p.2.val))
    have hf : Continuous f := ψ.continuous.comp (hc.comp (by fun_prop))
    have hn : f (0, k) ≠ 1 := by unfold f; simpa only [he]
    filter_upwards [h₁, hf.continuousAt.eventually_ne hn] with p hpx hp
    exact ⟨i, j, hij, x, hpx, hp⟩
  obtain ⟨c, hc', he⟩ := (eventually_mem_nhdsWithin.and
    (event.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ)))).exists
  refine ⟨c⁻¹ • L, by simp [h1], ?_⟩
  intro a b h ha hb k hk
  obtain ⟨i, j, hij, x, hx, he⟩ := he ⟨a,by omega⟩ ⟨b,by omega⟩ h k hk
  refine ⟨i, j, hij, c * x, hx.le, ?_⟩
  rw [← smul_eq_mul c x, ← Matrix.smul_single, mul_smul_comm, smul_mul_assoc,
    LinearMap.smul_apply, map_smul L, inv_smul_smul₀ (show c ≠ 0 from hc')]
  exact he

private theorem eventually_error_trivial (ψ : AddCharacter K) (hψ : ∀ᶠ x in 𝓝 0, ψ x = 1)
    (L : Mat →ₗ[K] K) :
    ∀ᶠ h in 𝓝 (1 : MGL n K), ∀ X ∈ {X : Mat | ∀ i j, X i j ∈ integers K},
      ψ (L (X * (h.val - 1))) = 1 := by
  have hc : IsCompact {X : Mat | ∀ i j, X i j ∈ integers K} :=
    isCompact_pi_infinite (fun i => isCompact_pi_infinite fun j =>
      isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace (integers K))))
  apply hc.eventually_forall_of_forall_eventually
  intro X _
  have hc : Continuous fun p : MGL n K × Mat => L (p.2 * (p.1.val - 1)) :=
    L.continuous_of_finiteDimensional.comp (by fun_prop)
  have hc' := hc.tendsto (1,X)
  simp only [Units.val_one, sub_self, mul_zero, map_zero] at hc'
  exact hc'.eventually hψ

private def log₁ (c : K) (g : MGL n K) := c⁻¹ • (g.val - 1)

omit [LocalFld K] [IsUltrametricDist K] in
private lemma log₁_mul (c : K) (g h : MGL n K) :
    log₁ c (g*h) = log₁ c g + log₁ c h + log₁ c g * (h.val - 1) := by
  unfold log₁
  rw [Units.val_mul, smul_mul_assoc, ← smul_add, ← smul_add]
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  congr 1
  abel

omit [LocalFld K] [IsUltrametricDist K] in
private lemma log₁_conj_root {c : K} (hc : c ≠ 0) (k : MGL n K)
    {i j : Fin n} (hij : i ≠ j) (x : K) :
    log₁ c (k⁻¹ * root hij (c * x) * k) = (k⁻¹).val * Matrix.single i j x * k.val := by
  rw [log₁, Units.val_mul, Units.val_mul, val_root, Matrix.transvection,
    ← smul_eq_mul c, ← Matrix.smul_single, mul_add, mul_one, add_mul, Units.inv_mul,
    add_sub_cancel_left, mul_smul_comm, smul_mul_assoc, inv_smul_smul₀ hc]

omit [LocalFld K] [IsUltrametricDist K] in
private lemma log₁_scalar {L : Mat →ₗ[K] K} (h1 : L 1 = 0) (c : K) (z : Kˣ) :
    L (log₁ c (MGL.scalar (Fin n) z)) = 0 := by
  change L (_ • (algebraMap K Mat z - 1)) = 0
  simp [Algebra.algebraMap_eq_smul_one, h1]

private lemma circle_ne (x : Circle) (hx : x ≠ 1) : Circle.toUnits x ≠ 1 :=
  fun h => hx (Subtype.ext (congrArg Units.val h))

private lemma log₁_int (m : ℕ) (g : MGL n K) (hg : g ∈ congrK n K m)
    (i j : Fin n) :
    log₁ ((uniformizer K : K)^m) g i j ∈ integers K := by
  rw [log₁, Matrix.smul_apply, smul_eq_mul]
  change ‖_ * _‖ ≤ 1
  have hp := pow_pos (norm_pos_iff.mpr (uniformizer K).ne_zero) m
  rw [norm_mul, norm_inv, norm_pow, inv_mul_le_iff₀ hp, mul_one]
  exact (mem_congrK_norm.mp hg).2 i j

private theorem exists_log_char (ψ : AddCharacter K) (L : Mat →ₗ[K] K) (h1 : L 1 = 0) :
    ∃ (m : ℕ) (χ : congrK n K m →* ℂˣ),
      (∀ᶠ g in 𝓝 (1 : MGL n K), ∃ h, χ ⟨g,h⟩ = 1) ∧
      (∀ x z, x.val = MGL.scalar (Fin n) z → χ x = 1) ∧
      ∀ g, χ g = Circle.toUnits (ψ (L (log₁ ((uniformizer K : K)^m) g.val))) := by
  have hψ : ∀ᶠ x in 𝓝 0, ψ x = 1 := by
    simpa only [AddCharacter.map_zero] using
      (IsLocallyConstant.iff_eventually_eq _).mp ψ.locallyConstant_ultra 0
  obtain ⟨m, -, hm⟩ := exists_congrK_subset (eventually_error_trivial ψ hψ L)
  let f := log₁ (n := n) ((uniformizer K : K)^m)
  have f1 : f 1 = 0 := by simp [f, log₁]
  let φ : congrK n K m →* Circle := {
    toFun g := ψ (L (f g.val))
    map_one' := by simp [f1]
    map_mul' g h := by
      have he : ψ (L (f g.val * (h.val.val - 1))) = 1 :=
        hm h.prop _ (log₁_int m g.val g.prop)
      change ψ (L (f (g.val * h.val))) = _
      unfold f at *
      rw [log₁_mul, map_add, ψ.map_add, he, mul_one, map_add, ψ.map_add]
  }
  refine ⟨m, Circle.toUnits.comp φ, ?_, ?_, fun _ => rfl⟩
  · have hc : Continuous f := by unfold f log₁; fun_prop
    have ht : Tendsto (fun g => L (f g)) (𝓝 1) (𝓝 0) := by
      simpa [Function.comp_def, f1] using (L.continuous_of_finiteDimensional.comp hc).tendsto 1
    filter_upwards [(isOpen_congrK n K m).mem_nhds (congrK n K m).one_mem,
      ht.eventually hψ] with g hg he
    exact ⟨hg, show Circle.toUnits (ψ (L (f g))) = 1 by rw [he, map_one]⟩
  · intro x z h
    change Circle.toUnits (ψ (L (log₁ _ x.val))) = 1
    rw [h, log₁_scalar h1, ψ.map_zero, map_one]

public theorem exists_detector (ψ : AddCharacter K) (hψ : ψ ≠ 1) (n : ℕ) :
    ∃ (H : Subgroup (MGL n K)) (χ : H →* ℂˣ), Detector H χ := by
  obtain ⟨L, h1, hd⟩ := bounded_test ψ hψ n
  obtain ⟨m, χ, ho, hs, he⟩ := exists_log_char ψ L h1
  refine ⟨_, χ, isCompact_congrK n K m, ho, hs, ?_⟩
  intro a b h ha hb g
  let s := Blocks.bin a b h
  obtain ⟨p, k, rfl⟩ := s.iwasawa g
  obtain ⟨i, j, hij, x, hx, he'⟩ := hd a b h ha hb k.val k.prop
  let c := (uniformizer K : K)^m
  have hn : i ≠ j := fun t => hij.ne (congrArg _ t)
  let u := root hn (c * x)
  have hu : u ∈ congrK n K m := by
    have hc : ord K c = m := by simp [c]
    rw [root_mem_congrK, AddValuation.map_mul, hc]
    exact le_add_of_nonneg_right (ord_nonneg.mpr hx)
  have hm := conj_mem_congrK ((maxK n K).inv_mem k.prop) hu
  rw [inv_inv] at hm
  refine ⟨⟨_, hm⟩, ?_, ?_⟩
  · have hu' : u ∈ s.unipotent K := s.root_mem_unipotent hij _
    simpa [mul_assoc] using s.conj_mem_unipotent p.prop hu'
  · rw [he]
    apply circle_ne
    change ψ (L (log₁ c (k.val⁻¹ * root hn _ * k.val))) ≠ _
    rw [log₁_conj_root (pow_ne_zero _ (uniformizer K).ne_zero)]
    exact he'

end OAI.RepresentationTheory.Langlands.SCusp
