module

public import OAI.NumberTheory.Transcendence.Deep.Weil.Profile
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# From pencil profiles to purity

A moment bound on an effective cycle gives a bound on its support.
This gives a weak bound on primitive middles via the pencil inequality,
hence the right bound everywhere by amplification.

Together with duality and rationality of Euler traces this will also yield
rational characteristic polynomials degree by degree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace SpecCycle

open Filter Topology

private theorem exists_phase (z : ℂ) :
    ∃ u : Circle, (‖z‖ : ℂ) * u = z := by
  by_cases h : z = 0
  · exact ⟨1, by simp [h]⟩
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
  refine ⟨⟨z / ‖z‖, by change dist _ _ = _; simp [h]⟩, ?_⟩
  exact mul_div_cancel₀ _ (by exact_mod_cast hn)

private theorem recurrent (s : Finset ℂ) :
    ∃ᶠ m : ℕ in atTop, ∀ z ∈ s, ‖z‖ ^ m * (1/2) ≤ (z ^ m).re := by
  choose u hu using exists_phase
  have h : ∀ᶠ v : ℂ → Circle in 𝓝 1, ∀ z ∈ (s : Set ℂ), (1/2 : ℝ) < (v z : ℂ).re := by
    rw [eventually_all_finite s.finite_toSet]
    intro z _
    have hc : Continuous fun v : ℂ → Circle => (v z : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_apply _))
    exact (hc.tendsto _).eventually (lt_mem_nhds (by norm_num))
  refine ((mapClusterPt_one_atTop_pow u).frequently h).mono fun m hm z hz => ?_
  have he := hm z hz
  rw [Pi.pow_apply, Circle.coe_pow] at he
  refine (mul_le_mul_of_nonneg_left he.le (by positivity)).trans_eq ?_
  rw [← Complex.re_ofReal_mul, Complex.ofReal_pow, ← mul_pow, hu]

/-- An upper bound for real parts of moments of an effective spectral cycle
bounds its support. -/
theorem norm_le_of_moment_re_le {S : SpecCycle ℂ} {C r : ℝ} (hr : 0 < r)
    (h : ∀ m : ℕ, 0 < m → (moment m S).re ≤ C * r ^ m)
    {a : ℂ} (ha : eAtom a ≤ S) : ‖a‖ ≤ r := by
  classical
  by_contra! hgt
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr).mpr hgt)
  let T := S - eAtom a
  have hT : 0 ≤ T := sub_nonneg.mpr ha
  obtain ⟨m,hm,hpos,hbig⟩ :=
    ((recurrent (insert a T.coeff.support)).and_eventually
      ((eventually_gt_atTop 0).and (ht.eventually (eventually_gt_atTop (2*C))))).exists
  have hp : 0 ≤ (moment m T).re := by
    rw [moment_eq_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun z hz => ?_
    rw [← Complex.ofReal_intCast, Complex.re_ofReal_mul]
    exact mul_nonneg (Int.cast_nonneg (hT z))
      (le_trans (by positivity) (hm z (Finset.mem_insert_of_mem hz)))
  dsimp [T] at hp
  rw [map_sub, moment_eAtom, Complex.sub_re, sub_nonneg] at hp
  have hs := (hm a (Finset.mem_insert_self ..)).trans (hp.trans (h m hpos))
  rw [div_pow, lt_div_iff₀ (pow_pos hr _)] at hbig
  linarith only [hs,hbig]

end SpecCycle

namespace Deep.Weil.Profile

open SpecCycle

variable {q d : ℕ} {X : Profile}

theorem PencilInput.middle_bound {n : ℕ} {Y W Q Pz : Profile}
    (H : PencilInput q d n X Y W Q Pz) (hq : 0 < q)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {a : ℂ} (ha : eAtom a ≤ prim d X) :
    ‖σ a‖ ^ 2 ≤ q := by
  obtain ⟨S, hS, hm⟩ := H.moment_certificate hq a ha
  have hS' := mapAtoms_mono σ hS
  rw [mapAtoms_eAtom, map_mul, map_pow, map_pow, map_natCast] at hS'
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 := one_pos.trans_le hq1
  apply le_of_mul_le_mul_right _ (pow_pos hq0 d)
  conv_lhs => rw [← Complex.norm_natCast q, ← norm_pow, ← norm_pow, ← norm_mul]
  refine norm_le_of_moment_re_le (C := 2*n) (by positivity) ?_ hS'
  intro m hpos
  obtain ⟨e,he⟩ := hm m hpos
  rw [moment_mapAtoms, eq_sub_of_add_eq he]
  simp only [map_sub, map_mul, map_add, map_natCast, map_pow, map_one]
  rw [show (1 + (q : ℂ)^m)*(n*((q : ℂ)^m)^d)-e =
      (((1+(q:ℝ)^m)*(n*((q:ℝ)^m)^d)-e : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]
  refine (sub_le_self _ (by positivity)).trans ?_
  calc
    _ ≤ ((q : ℝ)^m + q^m)*(n*((q:ℝ)^m)^d) :=
      mul_le_mul_of_nonneg_right (add_le_add_left (one_le_pow₀ hq1) _) (by positivity)
    _ = _ := by ring

/-- Existence of a pencil, possibly after taking a power of Frobenius. -/
def HasPencil (q d : ℕ) (X : Profile) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ X' Y W Q Pz n,
    (∀ i, pc i X' = powAtoms m (pc i X)) ∧ PencilInput (q^m) d n X' Y W Q Pz

theorem HasPencil.middle_bound (h : HasPencil q d X) (hq : 0 < q)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {a : ℂ} (ha : eAtom a ≤ prim d X) :
    ‖σ a‖ ≤ Real.sqrt q := by
  obtain ⟨m,hm,_,_,_,_,_,_,he,H⟩ := h
  have ha' := powAtoms_mono m ha
  rw [powAtoms_eAtom, prim, map_sub, ← he, ← he] at ha'
  have hb := H.middle_bound (pow_pos hq m) σ ha'
  rw [map_pow, norm_pow, pow_right_comm, Nat.cast_pow] at hb
  exact Real.le_sqrt_of_sq_le (le_of_pow_le_pow_left₀ (by positivity) (by positivity) hb)

/-- Unit bound on all normalized atoms and their conjugates. -/
def Small (X : Profile) : Prop :=
  ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (i : ℤ) (a : ℂ), eAtom a ≤ pc i X → ‖σ a‖ ≤ 1

theorem HLFamily.small {Good : ℕ → Profile → Prop} (h : HLFamily Good)
    (hq : 0 < q) (D : ℕ)
    (hp : ∀ d ≥ D, ∀ X, Good d X → HasPencil q d X)
    (hx : Good d X) : Small X :=
  fun σ _ _ => h.amplify σ _ D
    (fun d hd Y hy _ => (hp d hd Y hy).middle_bound hq σ) hx

/-- Duality upgrades the bound to equality. It suffices to know:
* each atom has some partner multiplying it into degree zero;
* degree-zero atoms are nonzero, and closed under squaring. -/
theorem small_upgrade (h : Small X) (h0 : 0 ≤ pc 0 X)
    (hs : ∀ a, eAtom a ≤ pc 0 X → a ≠ 0 ∧ eAtom (a*a) ≤ pc 0 X)
    (hd : ∀ i a, eAtom a ≤ pc i X →
      ∃ j b, eAtom b ≤ pc j X ∧ eAtom (a*b) ≤ pc 0 X)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (i : ℤ) (a : ℂ) (ha : eAtom a ≤ pc i X) :
    ‖σ a‖ = 1 := by
  obtain ⟨j,b,hb,hab⟩ := hd i a ha
  let s := (pc 0 X).coeff.support
  have mem a : a ∈ s ↔ eAtom a ≤ pc 0 X :=
    Finsupp.mem_support_iff.trans (eAtom_le h0).symm
  obtain ⟨c,hc,hmin⟩ := Finset.exists_min_image s (fun c => ‖σ c‖)
    ⟨_, (mem _).mpr hab⟩
  obtain ⟨hcn,hcc⟩ := hs c ((mem _).mp hc)
  refine le_antisymm (h σ i a ha) ?_
  calc
    _ ≤ ‖σ c‖ := by
      apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (σ.injective.ne_iff' (map_zero σ) |>.mpr hcn))
      rw [one_mul, ← norm_mul, ← map_mul]
      exact hmin _ ((mem _).mpr hcc)
    _ ≤ ‖σ (a*b)‖ := hmin _ ((mem _).mpr hab)
    _ ≤ ‖σ a‖ := by
      rw [map_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (h σ j b hb)

end Deep.Weil.Profile

namespace Deep.Weil

open SpecCycle Profile

/-- A pure spectral cycle of weight `i`. -/
structure PureCycle (q : ℕ) (i : ℤ) (s : SpecCycle ℂ) : Prop where
  invariant (σ : ℂ ≃ₐ[ℚ] ℂ) : mapAtoms σ s = s
  norm_sq (a : ℂ) : s.coeff a ≠ 0 → ‖a‖ ^ 2 = (q : ℝ) ^ i

variable {q : ℕ} {i : ℤ}

lemma PureCycle.zero : PureCycle q i 0 :=
  ⟨fun _ => map_zero _, fun _ ha => (ha rfl).elim⟩

lemma PureCycle.add {s t : SpecCycle ℂ} (hs : PureCycle q i s) (ht : PureCycle q i t) :
    PureCycle q i (s+t) where
  invariant σ := by rw [map_add, hs.invariant, ht.invariant]
  norm_sq a ha := by
    by_cases h : s.coeff a = 0
    · rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, h, zero_add] at ha
      exact ht.norm_sq _ ha
    · exact hs.norm_sq _ h

lemma PureCycle.sum {ι : Type*} (s : Finset ι) (f : ι → SpecCycle ℂ)
    (h : ∀ j ∈ s, PureCycle q i (f j)) :
    PureCycle q i (∑ j ∈ s, f j) :=
  Finset.sum_induction _ _ (fun _ _ => PureCycle.add) PureCycle.zero h

section

variable {X : Profile}

lemma Profile.invariant_euler
    (hc : ∀ m : ℕ, 0 < m → ∃ n : ℕ, count q m X = n) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    mapAtoms σ (euler q X) = euler q X := by
  apply moment_ext
  intro m
  rw [moment_mapAtoms]
  rcases m.eq_zero_or_pos with rfl | hm
  · simp only [moment_eq_sum, pow_zero, mul_one, map_sum, map_intCast]
  obtain ⟨n,hn⟩ := hc m hm
  rw [← count_def, hn, map_natCast]

/-- Separate a degree by absolute value, over any embedding. -/
private lemma recover (hq : 1 < q) (σ : ℂ ≃ₐ[ℚ] ℂ) (a : ℂ)
    (s : ℤ → SpecCycle ℂ) (hs : ∀ j, s j = eAtom (amp q j) * pc j X)
    (hn : ∀ j, (s j).coeff a ≠ 0 → ‖σ a‖ ^ 2 = (q : ℝ) ^ j) :
    (i.negOnePow : ℤ) * (s i).coeff a =
      if ‖σ a‖ ^ 2 = (q : ℝ) ^ i then (euler q X).coeff a else 0 := by
  classical
  by_cases h : ‖σ a‖ ^ 2 = (q : ℝ) ^ i
  swap
  · rw [ite_eq_right h, not_not.mp (mt (hn i) h), mul_zero]
  let d := insert i X.coeff.support
  have hz : ∀ j ∉ d, pc j X = 0 := fun _ hj =>
    Finsupp.notMem_support_iff.mp (mt Finset.mem_insert_of_mem hj)
  rw [ite_eq_left h, euler_sum q d hz, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [← hs, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  symm
  refine Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self i _) ?_
  intro j _ hji
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have he : (s j).coeff a = 0 := by
    by_contra hae
    exact hji (zpow_right_injective₀ (one_pos.trans hq') hq'.ne'
      ((hn j hae).symm.trans h))
  rw [he, mul_zero]

theorem Profile.pureCycle (hq : 1 < q)
    (hc : ∀ m : ℕ, 0 < m → ∃ n : ℕ, count q m X = n)
    (hn : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (j : ℤ) (a : ℂ), eAtom a ≤ pc j X → ‖σ a‖ = 1)
    (hx : ∀ j, 0 ≤ pc j X) (i : ℤ) :
    PureCycle q i (eAtom (amp q i) * pc i X) := by
  have hq0 := Nat.zero_lt_one.trans hq
  let s j := eAtom (amp q j) * pc j X
  have hm (σ : ℂ ≃ₐ[ℚ] ℂ) a j (ha : (s j).coeff a ≠ 0) :
      ‖σ a‖ ^ 2 = (q : ℝ) ^ j := by
    let b := (amp q j)⁻¹ * a
    have hb : eAtom b ≤ pc j X := by
      unfold b
      rw [map_mul]
      have := mul_le_mul_of_nonneg_left
        ((eAtom_le (mul_nonneg (eAtom_nonneg (amp q j)) (hx j))).mpr ha)
        (eAtom_nonneg (amp q j)⁻¹)
      rwa [← mul_assoc, ← map_mul _ _ (amp q j), inv_mul_cancel₀ (amp_ne _ _), map_one, one_mul] at this
    rw [show a = amp q j * b from (mul_inv_cancel_left₀ (amp_ne _ _) a).symm,
      map_mul, norm_mul, hn _ _ _ hb, mul_one, ← norm_pow, ← map_pow, amp_sq hq0,
      map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast]
  let idσ := AlgEquiv.refl (R := ℚ) (A₁ := ℂ)
  change PureCycle q i (s i)
  refine ⟨?_, fun a => hm idσ a i⟩
  intro σ
  ext z
  obtain ⟨a, rfl⟩ := σ.surjective z
  rw [coeff_mapAtoms σ.injective]
  apply mul_left_cancel₀ i.negOnePow.ne_zero
  rw [recover (X := X) hq σ a s (fun _ => rfl) (hm σ a),
    recover (X := X) hq idσ _ s (fun _ => rfl) (hm idσ _)]
  have he := coeff_mapAtoms σ.injective (euler q X) a
  rw [Profile.invariant_euler hc] at he
  rw [he]
  rfl

end

open Polynomial in
/-- Criterion usable with charpolys. The extra input is fixed field descent. -/
theorem PureCycle.polynomial {p : Polynomial ℂ} (hp : p.Monic)
    (h : PureCycle q i (rootCycle p))
    (fixed : ∀ z : ℂ, (∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ z = z) → z ∈ Set.range (algebraMap ℚ ℂ)) :
    (∃ f : Polynomial ℚ, f.map (algebraMap ℚ ℂ) = p) ∧
      (∀ a : ℂ, p.IsRoot a → ‖a‖ ^ 2 = (q : ℝ) ^ i) := by
  constructor
  · change p ∈ lifts (algebraMap ℚ ℂ)
    refine (lifts_iff_coeff_lifts p).mpr fun n => fixed _ fun σ => ?_
    have hm : p.map (σ : ℂ →+* ℂ) = p :=
      rootCycle_inj (IsAlgClosed.splits _) (hp.map _) (IsAlgClosed.splits _) hp
        ((rootCycle_map (IsAlgClosed.splits _) _).trans (h.invariant σ))
    exact (coeff_map (σ : ℂ →+* ℂ) n).symm.trans (congrArg (fun f => coeff f n) hm)
  · intro a ha
    exact h.norm_sq _ ((eAtom_le (rootCycle_nonneg _)).mp
      ((eAtom_le_rootCycle hp.ne_zero).mpr ha))

end Deep.Weil
end OAI.NumberTheory.Transcendence
