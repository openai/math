module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SelmerSelect
import OAI.NumberTheory.Transcendence.Modularity.Galois.Eisen
import OAI.NumberTheory.Transcendence.Modularity.Galois.AbsIrr
import OAI.NumberTheory.Transcendence.Modularity.Seed.Mild
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Perturbing a regular Frobenius test element

For each permissible open neighborhood, we can find **two** test elements
such that in every lift at least one has discriminant of uniformly bounded valuation.
The case of interest is p=2 and unipotent residual image for both elements.
Starting with g, the new element has the form
`(h g h⁻¹)^(8n) * g`. We use trace identities on 2×2 matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def

open Arith Local Filter Topology IsLocalRing Matrix
open scoped Classical

section
variable {G A : Type*} [Group G] [CommRing A]

def disc (r : GR G A) (g : G) : A := r.tr g ^ 2 - 4 * (r.det g).val

lemma map_disc {B : Type*} [CommRing B] (f : A →+* B) (r : GR G A) (g : G) :
    f (disc r g) = disc (r.map f) g := by
  simp [disc, map_ofNat]

/- For an element a of repeated eigenvalue (in the sense: zero discriminant) and a
conjugate g, tr(a^i g) follows a recurrence with repeated root. Here is the explicit
solution, valid over any commutative ring, even when 2 is not invertible. -/
private lemma recurrence (f : ℕ → A) (t d u : A)
    (ht : t ^ 2 = 4 * d)
    (h0 : f 0 = t)
    (h1 : f 1 = 2 * d + u)
    (hs : ∀ i, f (i + 2) = t * f (i + 1) - d * f i) (i : ℕ) :
    d * f (2 * i) = d ^ i * t * (d + i * u) ∧
    f (2 * i + 1) = d ^ i * (2 * d + (2 * i + 1) * u) := by
  induction i with
  | zero => dsimp; rw [h0, h1]; push_cast; constructor <;> ring
  | succ i hi =>
    have he : f (2 * i + 2) = d ^ i * t * (d + (i + 1) * u) := by
      rw [hs, hi.2, hi.1]
      ring
    rw [Nat.mul_succ, show 2 * i + 2 + 1 = 2 * i + 1 + 2 from rfl, hs (2 * i + 1),
      show 2 * i + 1 + 1 = 2 * i + 2 from rfl, he, hi.2, pow_succ, Nat.cast_succ]
    exact ⟨by ring, by linear_combination (d ^ i * (d + (i + 1) * u)) * ht⟩

/- If a^(2n)g also has discriminant zero, we get a constraint on n depending
on u = tr(a g) - 2 d, where d = det g. -/
private lemma factor (r : GR G A) (g a : G) (d u : A)
    (hd : (r.det g).val = d)
    (ht : r.tr a = r.tr g) (ha : r.det a = r.det g) (hu : u = r.tr (a * g) - 2 * d)
    (n : ℕ)
    (h : disc r g = 0)
    (h' : disc r (a ^ (2 * n) * g) = 0) :
    4 * n * u * (2 * d + n * u) = 0 := by
  rw [disc, sub_eq_zero, hd] at h
  rw [disc, map_mul, map_pow, ha, Units.val_mul, Units.val_pow_eq_pow_val, hd] at h'
  have e := (recurrence (fun i => r.tr (a ^ i * g)) (r.tr g) d u h (by simp)
    (by simp [hu])
    (fun i => by
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc, Seed.tr_step, ht, ha, hd])
    n).1
  have hu' : IsUnit d := hd ▸ Units.isUnit _
  apply ((hu'.pow (2 * n)).mul hu').mul_right_eq_zero.mp
  linear_combination d ^ 2 * h' - (d * r.tr (a ^ (2 * n) * g) + d ^ n * r.tr g * (d + n * u)) * e -
    d ^ (2 * n) * (d + n * u) ^ 2 * h

/- Rescale n by 4 to make the last factor a unit in the 2-adic application. -/
lemma perturb_mem (r : GR G A) (g h : G) (u : A)
    (hu : u = r.tr (h * g * h⁻¹ * g) - 2 * (r.det g).val)
    (n : ℕ) (I : Ideal A)
    (h0 : disc r g ∈ I) (h1 : disc r ((h * g * h⁻¹) ^ (8 * n) * g) ∈ I) :
    32 * n * u * ((r.det g).val + 2 * n * u) ∈ I := by
  let f := Ideal.Quotient.mk I
  replace h0 := Ideal.Quotient.eq_zero_iff_mem.mpr h0
  replace h1 := Ideal.Quotient.eq_zero_iff_mem.mpr h1
  rw [map_disc] at h0 h1
  rw [show 8 * n = 2 * (4 * n) by omega] at h1
  have hh := factor (r.map f) g (h * g * h⁻¹) (f (r.det g).val) (f u)
    (by rw [GR.det_map]; rfl) (GR.tr_conj ..) (by simp)
    (by rw [hu, map_sub, map_mul, map_ofNat, GR.tr_map]) (4 * n) h0 h1
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simp only [map_mul, map_add, map_ofNat, map_natCast]
  push_cast at hh
  linear_combination hh
end

/-- A conjugate giving nondegeneracy in the unipotent case. -/
lemma unipotent_test {G K : Type*} [Group G] [Field K] (r : GR G K)
    (d : ∀ g, r.det g = 1) (hr : r.AbsIrr) (g : G)
    (hg : r g ≠ 1) (ht : r.tr g = 2) :
    ∃ h, r.tr (h * g * h⁻¹ * g) ≠ 2 := by
  by_contra! he
  apply hg
  rw [← map_one r]
  apply hr.eq
  intro h
  have e := GR.tr_skein d (h * g * h⁻¹) g
  rw [he, GR.fricke d, GR.tr_conj, ht] at e
  rw [mul_one, ← sub_eq_zero, ← sq_eq_zero_iff]
  linear_combination e

variable {p : Nat.Primes} {ρ : Res p}

lemma perturb {g h : GQ} (hh : ρ.tr (h * g * h⁻¹ * g) ≠ 0) (hp : p.val = 2)
    (r : GR GQ (OBar p)) (hr : r.reduceBar = ρ.toBar)
    (n : ℕ) :
    ‖(32 * n : OBar p)‖ ≤ max ‖disc r g‖ ‖disc r ((h * g * h⁻¹) ^ (8 * n) * g)‖ := by
  let u := r.tr (h * g * h⁻¹ * g) - 2 * (r.det g).val
  have h2 : (2 : kBar p) = 0 := by
    convert CharP.cast_eq_zero (kBar p) p.val
    exact Nat.cast_ofNat.symm.trans (congrArg Nat.cast hp.symm)
  have hu : IsUnit u := by
    rw [← residue_ne_zero_iff_isUnit, show u = _ - _ from rfl, map_sub, map_mul, map_ofNat, h2,
      zero_mul, sub_zero, ← GR.tr_map, ← GR.reduceBar, hr, Res.toBar, GR.tr_map,
      map_ne_zero_iff _ (RingHom.injective _)]
    exact hh
  have hd : IsUnit ((r.det g).val + 2 * n * u) := by
    rw [← residue_ne_zero_iff_isUnit, map_add, map_mul, map_mul, map_ofNat, h2,
      zero_mul, zero_mul, add_zero, residue_ne_zero_iff_isUnit]
    exact Units.isUnit _
  obtain ⟨w, hw⟩ : ∃ w : OBar p, max ‖disc r g‖ ‖disc r ((h * g * h⁻¹) ^ (8 * n) * g)‖ = ‖w‖ :=
    (max_choice _ _).elim (fun hw => ⟨_, hw⟩) fun hw => ⟨_, hw⟩
  have hf := mem_span_iff_norm_le.mp (perturb_mem r g h u rfl n (Ideal.span {w})
    (mem_span_iff_norm_le.mpr (le_max_left .. |>.trans_eq hw))
    (mem_span_iff_norm_le.mpr (le_max_right .. |>.trans_eq hw)))
  rwa [norm_mul, norm_mul, isUnit_iff_norm.mp hu, isUnit_iff_norm.mp hd,
    mul_one, mul_one, ← hw] at hf

lemma Test.eventually {g : GQ} (h : Test ρ g) (hc : ρ.Good) :
    ∀ᶠ g' in 𝓝 g, Test ρ g' := by
  filter_upwards [(hc.continuous.tendsto g).eventually
    (show ∀ᶠ x in 𝓝 (ρ g), x = ρ g by simp [nhds_discrete])] with g' hg'
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rwa [hg'], by rwa [hg'], ?_⟩
  unfold GR.tr GR.det at h3 ⊢
  simp only [MonoidHom.comp_apply] at h3 ⊢
  rwa [hg']

/-- Uniform discrimination by a pair of test elements. -/
lemma Demand.pair (hc : ρ.Good) {s} (hs : Demand ρ s) :
    ∃ (f : Bool → GQ) (ε : ℝ), 0 < ε ∧
      (∀ b, f b ∈ s ∧ Test ρ (f b) ∧ cycQ p (f b) = 1) ∧
      ∀ r : GR GQ (OBar p), r.reduceBar = ρ.toBar → ∃ b, ε ≤ ‖disc r (f b)‖ := by
  obtain ⟨g, hg, ht, hc'⟩ := hs.reach
  by_cases hd : disc ρ g ≠ 0
  · refine ⟨fun _ => g, 1, zero_lt_one, fun _ => ⟨hg, ht, hc'⟩, fun r hr => ⟨false, le_of_eq ?_⟩⟩
    symm
    rwa [← isUnit_iff_norm, ← residue_ne_zero_iff_isUnit, map_disc, ← GR.reduceBar, hr,
      Res.toBar, ← map_disc, map_ne_zero_iff _ (RingHom.injective _)]
  rw [not_ne_iff, disc, sub_eq_zero] at hd
  have hp : p.val = 2 := by_contra fun h => ht.disc h hd
  have h2 : (2 : ZMod p) = 0 :=
    Nat.cast_ofNat.symm.trans ((congrArg Nat.cast hp.symm).trans (ZMod.natCast_self _))
  rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, h2, zero_pow two_ne_zero, zero_mul, sq_eq_zero_iff] at hd
  obtain ⟨h, hh⟩ := unipotent_test _ hc.det_ker hc.strong
    ⟨g, (cycQ p).mem_ker.mpr hc'⟩
    (fun eq => ht.nonscalar ⟨1, (congrArg Units.val eq).trans (one_smul _ _).symm⟩) (hd.trans h2.symm)
  let a : GQ := h.val * g * h.val⁻¹
  have hc'' : cycQ p a = 1 := by simp [a, hc']
  have ho : ∀ᶠ x : GQ in 𝓝 1, x * g ∈ s ∧ Test ρ (x * g) :=
    (show Tendsto (· * g) (𝓝 1) (𝓝 g) by simpa using (continuous_mul_const g).tendsto 1).eventually
      ((eventually_mem_set.mpr (hs.isOpen.mem_nhds hg)).and (ht.eventually hc))
  obtain ⟨n, hy, hn⟩ := (((mapClusterPt_one_atTop_pow (a ^ 8)).frequently ho).and_eventually
    (eventually_gt_atTop 0)).exists
  rw [← pow_mul] at hy
  rw [h2] at hh
  refine ⟨(fun b => if b then a ^ (8 * n) * g else g), ‖(32 * n : OBar p)‖,
    by rw [norm_pos_iff]; exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn.ne'), ?_, ?_⟩
  · rintro (_|_)
    · exact ⟨hg, ht, hc'⟩
    · exact ⟨hy.1, hy.2, by simp [hc'', hc']⟩
  · intro r hr
    exact (le_max_iff.mp (perturb (g := g) (h := h.val) hh hp r hr n)).elim (fun e => ⟨false, e⟩)
      (fun e => ⟨true, e⟩)

end OAI.NumberTheory.Transcendence.Modularity.Def
