module

public import OAI.NumberTheory.Transcendence.Modularity.Def.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Def.Perturb
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.Hall.Finite

/-!
# Choosing auxiliary primes

Any condition met eventually in the Selmer test filter can be imposed
at arbitrarily deep auxiliary level. We use some fixed number m of
primes and ensure gap separation on a target lift and also on a positive
fraction of any given finite family. All this holds under the good residual
hypotheses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def

open Arith Local Filter Topology IsLocalRing Matrix
open scoped Classical

variable {p : Nat.Primes} {ρ : Res p}

lemma gap_mul_det {A : Type*} [CommRing A] (r : GR GQ A) (q : Nat.Primes) :
    r.gap q * (r.det (FrobQ q)).val =
      q.val * (r.tr (FrobQ q)) ^ 2 - (q.val + 1 : A) ^ 2 * (r.det (FrobQ q)).val := by
  rw [GR.gap, sub_mul, mul_assoc, Units.inv_mul, mul_one]

/-- Gap norm as a function on the Galois group. -/
def wide (r : GR GQ (OBar p)) (g : GQ) : ℝ :=
  let q := algebraMap ℤ_[p] (OBar p) (cycQ p g).val
  ‖q * (r.tr g) ^ 2 - (q + 1) ^ 2 * (r.det g).val‖

lemma continuous_wide {r : GR GQ (OBar p)} (hr : Continuous r) : Continuous (wide r) :=
  let h := (continuous_algebraMap ℤ_[p] (OBar p)).comp
    (Units.continuous_val.comp (continuous_cycQ p))
  ((h.mul ((GR.continuous_tr hr).pow 2)).sub
    (((h.add continuous_const).pow 2).mul (Units.continuous_val.comp (GR.continuous_det hr)))).norm

lemma wide_eq (r : GR GQ (OBar p)) {g} (hg : cycQ p g = 1) :
    wide r g = ‖disc r g‖ := by
  rw [wide, hg, Units.val_one, map_one]
  rw [one_mul, disc, show (1 + 1 : OBar p) ^ 2 = 4 by ring]

private lemma conjugate_char {M : Type*} [CommGroup M] (χ : GQ →* M) (h g : GQ) :
    χ (h * g * h⁻¹) = χ g := by simp

lemma wide_frob (r : GR GQ (OBar p)) {q : Nat.Primes} (hq : q ≠ p) (h : GQ) :
    wide r (h * FrobQ q * h⁻¹) = ‖r.gap q‖ := by
  rw [wide, GR.tr_conj, conjugate_char, conjugate_char, cycQ_FrobQ hq,
    map_natCast, ← gap_mul_det, norm_mul, isUnit_iff_norm.mp (Units.isUnit _), mul_one]

lemma Test.of_conjugate {g h : GQ} (ht : Test ρ (h * g * h⁻¹)) : Test ρ g where
  nonscalar := by
    rintro ⟨a, e⟩
    refine ht.nonscalar ⟨a, ?_⟩
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, e,
      mul_smul_comm, mul_one, smul_mul_assoc, Units.mul_inv]
  ord := by
    rw [SemiconjBy.orderOf_eq (ρ h)
      (show SemiconjBy (ρ h) (ρ g) (ρ (h * g * h⁻¹)) by simp [SemiconjBy])]
    exact ht.ord
  disc := by simpa only [GR.tr_conj, conjugate_char] using ht.disc

/-- First call the pair perturbation lemma to shrink the open so the target
works; then call it again to cover all lifts. -/
lemma Demand.targetPair (hc : ρ.Good) {s} (hs : Demand ρ s)
    (X : Option (GR GQ (OBar p))) (hX : ∀ x ∈ X, Continuous x ∧ x.reduceBar = ρ.toBar) :
    ∃ (f : Bool → GQ) (ε : ℝ), 0 < ε ∧
      (∀ b, f b ∈ s ∧ Test ρ (f b) ∧ cycQ p (f b) = 1) ∧
      (∀ x ∈ X, ∀ b, ε ≤ wide x (f b)) ∧
      ∀ r : GR GQ (OBar p), r.reduceBar = ρ.toBar → ∃ b, ε ≤ wide r (f b) := by
  obtain ⟨t, δ, hδ, hts, ht, h⟩ :
      ∃ (t : Set GQ) (δ : ℝ), 0 < δ ∧ t ⊆ s ∧ Demand ρ t ∧ ∀ x ∈ X, ∀ g ∈ t, δ ≤ wide x g := by
    cases X with
    | none => exact ⟨s, 1, zero_lt_one, Set.Subset.rfl, hs, by simp⟩
    | some x =>
      obtain ⟨f, ε, hε, hf, h⟩ := hs.pair hc
      obtain ⟨cx, rx⟩ := hX x rfl
      obtain ⟨b, hb⟩ := h x rx
      refine ⟨s ∩ {g | ε / 2 < wide x g}, ε / 2, half_pos hε, Set.inter_subset_left,
        ⟨hs.isOpen.inter (isOpen_lt continuous_const (continuous_wide cx)),
          f b, ⟨(hf b).1, ?_⟩, (hf b).2⟩, ?_⟩
      · exact lt_of_lt_of_le (half_lt_self hε) (hb.trans_eq (wide_eq x (hf b).2.2).symm)
      · simp only [Option.mem_some_iff, forall_eq']
        exact fun g hg => hg.2.le
  obtain ⟨f, ε, hε, hf, hf'⟩ := ht.pair hc
  refine ⟨f, min ε δ, lt_min hε hδ, fun b => ⟨hts (hf b).1, (hf b).2⟩,
    fun x hx b => min_le_of_right_le (h x hx _ (hf b).1), fun r hr => ?_⟩
  obtain ⟨b, hb⟩ := hf' r hr
  exact ⟨b, min_le_of_left_le (hb.trans_eq (wide_eq r (hf b).2.2).symm)⟩

private lemma pigeon {I J : Type} [Finite I] [Finite J] [Nonempty J] (f : I → J) :
    ∃ (b : J) (s : Finset I), Nat.card I ≤ Nat.card J * s.card ∧ ∀ i ∈ s, f i = b := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  obtain ⟨b, hb⟩ := Fintype.exists_le_sum_fiber_of_nsmul_le_sum f
    (w := fun _ => Fintype.card J) (b := Fintype.card I) (by simp [Nat.mul_comm])
  exact ⟨b, Finset.univ.filter (fun i => f i = b),
    by simpa [Nat.card_eq_fintype_card, Nat.mul_comm] using hb,
    fun _ hi => (Finset.mem_filter.mp hi).2⟩

private lemma distinct {I J : Type} [Fintype I] {P : I → J → Prop}
    (h : ∀ i, ∃ᶠ j in cofinite, P i j) :
    ∃ f, Function.Injective f ∧ ∀ i, P i (f i) := by
  choose t ht hc using fun i =>
    (frequently_cofinite_iff_infinite.mp (h i)).exists_subset_card_eq (Fintype.card I)
  have ub (s : Finset I) : s.card ≤ (s.biUnion t).card := by
    obtain rfl|⟨i, hi⟩ := s.eq_empty_or_nonempty
    · simp
    exact s.card_le_univ.trans ((hc i).ge.trans (Finset.card_le_card fun _ hj =>
      Finset.mem_biUnion.mpr ⟨i, hi, hj⟩))
  obtain ⟨f, hf, hf'⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp ub
  exact ⟨f, hf, fun i => ht i (hf' i)⟩

lemma Test.gap_ne {q : Nat.Primes} (ht : Test ρ (FrobQ q))
    (hm : q.val ≡ 1 [MOD p.val]) (hp : p.val ≠ 2) :
    ρ.gap q ≠ 0 := by
  intro h
  have hf := gap_mul_det ρ q
  rw [h, zero_mul, (ZMod.natCast_eq_natCast_iff ..).mpr hm, Nat.cast_one, one_mul,
    show (1 + 1 : ZMod p) ^ 2 = 4 by ring] at hf
  exact ht.disc hp (sub_eq_zero.mp hf.symm)

variable [FrobeniusDensity]

lemma Test.primes (hc : ρ.Good) {g} (ht : Test ρ g) (hg : cycQ p g = 1)
    {P : GQ → Prop} (hP : ∀ᶠ x in 𝓝 g, P x) (d : ℕ) :
    ∃ᶠ q in cofinite, Test ρ (FrobQ q) ∧ q.val ≡ 1 [MOD p.val ^ d] ∧
      ∃ h, P (h * FrobQ q * h⁻¹) := by
  have hm : ∀ᶠ x in 𝓝 g, (modCyc (p.val ^ d) x).val = 1 :=
    ((Units.continuous_val.comp (continuous_modCyc (p.val ^ d))).tendsto g).eventually
      (p := fun x => x = 1)
      (by simp [Function.comp_apply, ← cycQ_toZModPow, hg, nhds_discrete])
  refine ((frequently_FrobQ (((ht.eventually hc).and hm).and hP)).and_eventually
    (eventually_cofinite_ne p)).mono ?_
  rintro q ⟨⟨h, ⟨ht', hm'⟩, hP'⟩, hq⟩
  refine ⟨ht'.of_conjugate, ?_, h, hP'⟩
  rw [conjugate_char, ← cycQ_toZModPow, cycQ_FrobQ hq, map_natCast] at hm'
  rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]

omit [FrobeniusDensity] in
lemma CanChoose.mono {S : Finset Nat.Primes} {m : ℕ} {W V}
    (h : CanChoose ρ S m W)
    (hv : ∀ Q, Q.card = m → Disjoint Q S → W Q → V Q) :
    CanChoose ρ S m V := by
  intro X hX
  obtain ⟨C, hC, h⟩ := h X hX
  refine ⟨C, hC, ?_⟩
  intro d I _ r c a
  obtain ⟨Q, hq, hw⟩ := h d I r c a
  exact ⟨Q, hq, hv Q hq.card hq.disjoint hw⟩

theorem canChoose (hc : ρ.Good) (ht : ∃ g, Test ρ g ∧ cycQ p g = 1)
    (S : Finset Nat.Primes) {W : Finset Nat.Primes → Prop} (hw : ∀ᶠ Q in Enforce ρ, W Q) :
    ∃ m, 10 ≤ m ∧ CanChoose ρ S m W := by
  obtain ⟨d₀, B, U, hU, hw⟩ := (eventually_enforce _).mp hw
  let J := U ⊕ Fin 10
  let T : J → Set GQ := Sum.elim Subtype.val (fun _ => Set.univ)
  have ht' : Demand ρ Set.univ := ⟨isOpen_univ, by simpa⟩
  have hT : ∀ j, Demand ρ (T j) := by rintro (u|_); exact hU _ u.property; exact ht'
  refine ⟨Fintype.card J, by simp [J], ?_⟩
  intro X hX
  -- For each prime to be chosen, find two candidate test elements.
  choose f ε hε hf good discr using fun j => (hT j).targetPair hc X hX
  have hpow : ∀ᶠ C in atTop, ∀ j, 1 < ε j * (p.val : ℝ) ^ C :=
    eventually_all.mpr fun j =>
      (Tendsto.const_mul_atTop (hε j)
        (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast p.2.one_lt))).eventually
        (eventually_gt_atTop _)
  obtain ⟨C, hpow', hC⟩ := (hpow.and (eventually_gt_atTop (Nat.card (J → Bool)))).exists
  refine ⟨C, Nat.zero_le _ |>.trans_lt hC, ?_⟩
  intro d I _ r cr hr
  -- Pigeonhole target family into at most 2^m buckets.
  choose codes hc' using fun i j => discr j _ (hr i)
  obtain ⟨b, s, hs, e⟩ := pigeon codes
  -- Transfer bounds throughout a neighborhood.
  have hn (j) : ∀ᶠ g in 𝓝 (f j (b j)), g ∈ T j ∧
      (∀ x ∈ X, 1 ≤ wide x g * (p.val : ℝ) ^ C) ∧
      (∀ i ∈ s, 1 ≤ wide (r i) g * (p.val : ℝ) ^ C) := by
    have k (x : GR GQ (OBar p)) (c : Continuous x) (h : ε j ≤ wide x (f j (b j))) :=
      (((continuous_wide c).mul continuous_const).tendsto _).eventually
        (le_mem_nhds ((hpow' j).trans_le (mul_le_mul_of_nonneg_right h (by positivity))))
    refine eventually_and.mpr ⟨(hT j).isOpen.mem_nhds (hf _ _).1, eventually_and.mpr ⟨?_, ?_⟩⟩
    · have fx : Set.Finite {x | x ∈ X} := by cases X <;> simp
      exact (eventually_all_finite fx).mpr fun x hx => k _ (hX x hx).1 (good j x hx _)
    · exact s.eventually_all.mpr fun i hi => k _ (cr i) (by rw [← e i hi]; exact hc' ..)
  have big : ∀ᶠ q : Nat.Primes in cofinite, q ≠ p ∧ q ∉ S ∧ max B d < q.val :=
    have hv : Tendsto (fun q : Nat.Primes => q.val) cofinite atTop :=
      Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite
    (eventually_cofinite_ne p).and
      (Filter.Eventually.and S.finite_toSet.compl_mem_cofinite (hv.eventually (eventually_gt_atTop _)))
  -- Realize these neighborhoods by distinct Frobenii.
  obtain ⟨q, hi, hq⟩ := distinct fun j =>
    (((hf j (b j)).2.1.primes hc (hf ..).2.2 (hn j) (d₀ + d + 1)).and_eventually big)
  let Q := Finset.univ.image q
  have allQ {P : Nat.Primes → Prop} (all : ∀ j, P (q j)) : ∀ t ∈ Q, P t :=
    fun t h => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h; exact all _
  have meets : Meets ρ (d₀ + d + 1) (max B d) U Q := by
    refine ⟨allQ (fun j => (hq j).2.2.2), allQ (fun j => (hq j).1.2.1),
      allQ (fun j => (hq j).1.1), ?_⟩
    intro u hu
    let j : J := Sum.inl ⟨u, hu⟩
    obtain ⟨h, hh⟩ := (hq j).1.2.2
    exact ⟨q j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, h, hh.1⟩
  have compat : Meets ρ d d U Q := meets.mono _ (by omega) (le_max_right ..) le_rfl
  refine ⟨Q, ?_, hw Q (meets.mono _ (by omega) (le_max_left ..) le_rfl)⟩
  refine ⟨(Finset.card_image_of_injective _ hi).trans Finset.card_univ,
    Finset.disjoint_left.mpr ?_, compat.congr, compat.large, ?_, ?_,
    s, hs.trans (Nat.mul_le_mul_right _ hC.le), ?_⟩
  · exact allQ (fun j => (hq j).2.2.1)
  · intro hp t htt
    exact (meets.test t htt).gap_ne ((meets.congr t htt).of_dvd (dvd_pow_self _ (by omega))) hp
  · intro x hx
    refine allQ (fun j => ?_)
    obtain ⟨h, hh⟩ := (hq j).1.2.2
    rw [← wide_frob x (hq j).2.1 h]
    exact hh.2.1 x hx
  · intro i hi
    refine allQ (fun j => ?_)
    obtain ⟨h, hh⟩ := (hq j).1.2.2
    rw [← wide_frob (r i) (hq j).2.1 h]
    exact hh.2.2 i hi

end OAI.NumberTheory.Transcendence.Modularity.Def
