module

public import OAI.NumberTheory.Transcendence.Deep.Vertical.PDLocal

/-!
# Shrinking patches around a valuation

We use patches specified by membership of finitely many field elements in the
valuation ring. On each patch we have a ring `R` of regular functions (in the sense
of absolute Riemann-Zariski spaces, i.e. the intersection of all the valuation
rings), and PD periods. They extend any given value, after enough shrinking.

An atlas adds a larger ring `A`; these rings must exhaust the field. We will use
a pair of schemes over each patch, over A and R respectively. We give factorization
lemmas for finite-type charts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.Rel

open Filter Topology

variable {F : Type*} [Field F] {v : RZ F}

structure Patch (v : RZ F) where
  /-- Parameters required integral. -/
  s : Set F
  finite : s.Finite
  bounded : s ⊆ v.ring

namespace Patch

instance : Preorder (Patch v) := Preorder.lift s

lemma subset {U V : Patch v} (h : U ≤ V) : U.s ⊆ V.s := h

instance : Nonempty (Patch v) := ⟨⟨∅, Set.finite_empty, Set.empty_subset _⟩⟩

instance : IsDirectedOrder (Patch v) :=
  ⟨fun U V => ⟨⟨U.s ∪ V.s, U.finite.union V.finite, Set.union_subset U.bounded V.bounded⟩,
    Set.subset_union_left, Set.subset_union_right⟩⟩

def zone (U : Patch v) := RZ.over U.s

lemma zone_anti : Antitone (zone (v := v)) := fun _ _ h => RZ.over_anti (subset h)

lemma mem (U : Patch v) : v ∈ U.zone := U.bounded

lemma nhds (U : Patch v) : U.zone ∈ 𝓝 v := (RZ.isOpen_over U.finite).mem_nhds U.mem

abbrev R (U : Patch v) : Subring F := RZ.regular U.zone

lemma mem_R {U : Patch v} {x : F} (h : x ∈ U.s) : x ∈ U.R :=
  RZ.subset_regular_over _ h

lemma of_mem {U : Patch v} {x : F} (h : x ∈ U.R) : x ∈ v.ring :=
  h _ U.mem

lemma mono : Monotone (R (v := v)) := fun _ _ h => RZ.regular_anti (zone_anti h)

lemma eventually_s {x : F} (h : x ∈ v.ring) : ∀ᶠ U : Patch v in atTop, x ∈ U.s :=
  let U : Patch v := ⟨{x}, Set.finite_singleton x, Set.singleton_subset_iff.mpr h⟩
  (eventually_ge_atTop U).mono fun _ h' => subset h' rfl

lemma eventually_R {x : F} (h : x ∈ v.ring) : ∀ᶠ U : Patch v in atTop, x ∈ U.R :=
  (eventually_s h).mono fun _ => mem_R

variable {U V : Patch v}

def final (U : Patch v) : U.R →+* v.ring := RZ.regularStalk U.mem

def step (h : U ≤ V) : U.R →+* V.R := Subring.inclusion (mono h)

@[simp] lemma val_final (a : U.R) : (U.final a : F) = a := rfl

@[simp] lemma val_step (h : U ≤ V) (a : U.R) : (step h a : F) = a := rfl

lemma injective_final : Function.Injective U.final :=
  fun _ _ h => Subtype.ext (congrArg (fun x : v.ring => (x : F)) h)

lemma final_step (h : U ≤ V) : V.final.comp (step h) = U.final := rfl

lemma step_trans {W : Patch v} (h : U ≤ V) (k : V ≤ W) :
    step (h.trans k) = (step k).comp (step h) := rfl

lemma final_dvd {a b : U.R} (h : U.final a ∣ U.final b) :
    ∀ᶠ V : Patch v in atTop, ∀ h : U ≤ V, step h a ∣ step h b := by
  obtain ⟨c, he⟩ := h
  filter_upwards [eventually_R c.property] with V hV huv
  exact ⟨⟨_, hV⟩, Subtype.ext (congrArg (fun x : v.ring => (x : F)) he)⟩

lemma final_surj_red (m : ℕ) (a : Red m v.ring) :
    ∀ᶠ U : Patch v in atTop, ∃ b, Red.map m U.final b = a := by
  obtain ⟨x, rfl⟩ := Red.surj _ _ a
  filter_upwards [eventually_R x.property] with U h
  exact ⟨Red.of _ _ ⟨_, h⟩, Red.map_of ..⟩

lemma final_ker_red {m : ℕ} {a : Red m U.R} (h : Red.map m U.final a = 0) :
    ∀ᶠ V : Patch v in atTop, ∀ huv : U ≤ V, Red.map m (step huv) a = 0 := by
  obtain ⟨x, rfl⟩ := Red.surj _ _ a
  rw [Red.map_of, Red.zero, ← map_natCast U.final] at h
  filter_upwards [final_dvd h] with V hv huv
  rw [Red.map_of, Red.zero, ← map_natCast (step huv)]
  exact hv huv

/-! ### Direct-limit calculation for periods -/
variable [CharZero F] [IsAlgClosed F] {p : ℕ} [Fact p.Prime] {l n : ℕ}

open PD

/-- Extend a period to a sufficiently small patch. -/
lemma extend_period (x : PD p v.ring l n) :
    ∀ᶠ U : Patch v in atTop, ∃ y, PD.map p l n U.final y = x := by
  have approx (i : ℕ) (hi : i ≤ l) :
      ∀ᶠ U : Patch v in atTop, ∃ y,
        x - PD.map p l n U.final y ∈ fil p v.ring l n i := by
    induction i with
    | zero => exact .of_forall fun _ => ⟨0, by rw [fil_zero]; trivial⟩
    | succ i ih =>
      obtain ⟨U, y, hy⟩ := (ih (Nat.le_of_succ_le hi)).exists
      have il : (i : ℕ∞) < l := by exact_mod_cast (show i < l from hi)
      let e := FontaineBase.root p U.R
      filter_upwards [eventually_ge_atTop U,
        final_surj_red _ (symMod (e.map U.final) i (x - PD.map _ _ _ U.final y))]
        with V h ⟨b, hb⟩
      obtain ⟨c, hc⟩ := θmod_surj (zero_le.trans_lt il) _ b
      use PD.map _ _ _ (step h) y + c * γ l n (e.map (step h)) i
      rw [map_add, ← PD.map_comp, final_step, map_mul, map_γ, ← sub_sub]
      refine (symMod_eq_iff (e.map U.final) il hy _).mp ?_
      rw [θmod_map, hc, hb]
  simpa only [fil_bot (show (l : ℕ∞) ≤ l from le_rfl), Ideal.mem_bot, sub_eq_zero,
    eq_comm (a := x)] using approx _ le_rfl

lemma shrink_fil {x : PD p U.R l n} {i : ℕ} (hi : i ≤ l)
    (h : PD.map p l n U.final x ∈ fil p v.ring l n i) :
    ∀ᶠ V : Patch v in atTop, ∀ huv : U ≤ V,
      PD.map p l n (step huv) x ∈ fil p V.R l n i := by
  induction i with
  | zero => exact .of_forall fun _ _ => by rw [fil_zero]; trivial
  | succ i ih =>
    obtain ⟨V, huv, hV⟩ := ((eventually_ge_atTop U).and
      (ih (Nat.le_of_succ_le hi) (fil_anti (Nat.le_succ i) h))).exists
    have il : (i : ℕ∞) < l := by exact_mod_cast (show i < l from hi)
    let e := FontaineBase.root p V.R
    have hz : Red.map _ V.final (symMod e i (PD.map _ _ _ (step huv) x)) = 0 := by
      rw [← symMod_map _ il _ (hV huv),
        symMod_zero _ il (map_fil _ (hV huv)), ← PD.map_comp, final_step]
      exact h
    filter_upwards [eventually_ge_atTop V, final_ker_red hz] with W hvw hW _
    rw [step_trans huv hvw, PD.map_comp]
    refine (symMod_zero (e.map (step hvw)) il (map_fil _ (hV huv))).mp ?_
    rw [symMod_map e il _ (hV huv), hW]

lemma shrink_eq {x y : PD p U.R l n}
    (h : PD.map p l n U.final x = PD.map p l n U.final y) :
    ∀ᶠ V : Patch v in atTop, ∀ huv : U ≤ V,
      PD.map p l n (step huv) x = PD.map p l n (step huv) y := by
  simpa only [fil_bot (show (l : ℕ∞) ≤ l from le_rfl), Ideal.mem_bot, map_sub, sub_eq_zero]
    using shrink_fil (x := x-y) le_rfl (by rw [map_sub, h, sub_self]; exact zero_mem _)

/-! ### Persistence

At valuations from absolute values, non-vanishing of a period persists after
shrinking, even for arbitrary homomorphisms to Fontaine domains with p nonunit.
Indeed after shrinking to make the correct symbol available, we need this for
elements mod p^n. To keep such an x nonzero, use a witness of divisibility of
(p^n)^N by p x^N.
-/
variable {K : Type*} [NormedField K] (σ : F →+* K)
    (hσ : ∀ x : F, x ∈ v.ring ↔ ‖σ x‖ ≤ 1)
include hσ

omit [CharZero F] [IsAlgClosed F] in
private theorem dvd_norm (x y : v.ring) (h : ‖σ y‖ ≤ ‖σ x‖) : x ∣ y := by
  by_cases hx : (x : F) = 0
  · rw [hx, map_zero, norm_zero, norm_le_zero_iff, map_eq_zero] at h
    rw [show y = 0 from Subtype.ext h]
    exact dvd_zero _
  refine ⟨⟨(y : F)/x, (hσ _).mpr ?_⟩, Subtype.ext (mul_div_cancel₀ (y : F) hx).symm⟩
  rw [map_div₀, norm_div, div_le_one (norm_pos_iff.mpr ((map_ne_zero σ).mpr hx))]
  exact h

variable (D : Type*) [CommRing D] [IsDomain D] [CharZero D]

omit [IsAlgClosed F] in
lemma preserve_red {a : Red (p^n) U.R}
    (h : Red.map (p^n) U.final a ≠ 0) (hp : ¬ IsUnit (p : D)) :
    ∀ᶠ V : Patch v in atTop, ∀ (huv : U ≤ V) (f : V.R →+* D),
      Red.map (p^n) (f.comp (step huv)) a ≠ 0 := by
  obtain ⟨x, rfl⟩ := Red.surj _ _ a
  rw [Red.map_of, Ne, Red.zero] at h
  have hq : ‖σ (p^n : ℕ)‖ < ‖σ x‖ := by
    by_contra! hq
    exact h (dvd_norm σ hσ _ _ (by simpa using hq))
  have hx : 0 < ‖σ x‖ := (norm_nonneg _).trans_lt hq
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (norm_pos_iff.mpr ((map_ne_zero σ).mpr (NeZero.ne (p : F)))) ((div_lt_one hx).mpr hq)
  rw [div_pow, div_lt_iff₀ (pow_pos hx _)] at hN
  have : U.final (x^N*p) ∣ U.final ((↑(p^n : ℕ))^N) :=
    dvd_norm σ hσ _ _ (by simpa [norm_pow, norm_mul, mul_comm] using hN.le)
  filter_upwards [final_dvd this] with V hV huv f
  rw [Red.map_of, Ne, Red.zero, RingHom.comp_apply]
  intro hdiv
  have h' := map_dvd f (hV huv)
  simp only [map_mul, map_pow, map_natCast] at h'
  exact hp (isUnit_of_dvd_one ((mul_dvd_mul_iff_left
    (pow_ne_zero N (NeZero.ne (↑(p^n : ℕ) : D)))).mp
    ((mul_dvd_mul_right (pow_dvd_pow_of_dvd hdiv N) _).trans (by rwa [mul_one]))))

variable [FontaineBase p D]

lemma preserve_period {x : PD p U.R l n}
    (h : PD.map p l n U.final x ≠ 0) (hp : ¬ IsUnit (p : D)) :
    ∀ᶠ V : Patch v in atTop, ∀ (huv : U ≤ V) (f : V.R →+* D),
      PD.map p l n (f.comp (step huv)) x ≠ 0 := by
  classical
  have hnot : PD.map p l n U.final x ∉ fil p v.ring l n l := by
    rwa [fil_bot le_rfl, Ideal.mem_bot]
  let P (i : ℕ) := PD.map p l n U.final x ∈ fil p v.ring l n i
  obtain ⟨i, hi, hx, hxx⟩ : ∃ i < l, P i ∧ ¬P (i+1) := by
    by_contra! h
    exact hnot ((show ∀ j ≤ l, P j from fun j hj => by
      induction j with
      | zero => unfold P; rw [fil_zero]; trivial
      | succ j ih => exact h j hj (ih (Nat.le_of_succ_le hj))) l le_rfl)
  have il : (i : ℕ∞) < l := by exact_mod_cast hi
  obtain ⟨V, huv, hV⟩ := ((eventually_ge_atTop U).and (shrink_fil hi.le hx)).exists
  let e := FontaineBase.root p V.R
  have hn : Red.map _ V.final (symMod e i (PD.map _ _ _ (step huv) x)) ≠ 0 := by
    rw [← symMod_map _ il _ (hV huv), Ne, symMod_zero _ il (map_fil _ (hV huv)),
      ← PD.map_comp, final_step]
    exact hxx
  filter_upwards [eventually_ge_atTop V, preserve_red σ hσ D hn hp]
    with W hvw hW _ f hx
  apply hW hvw f
  rw [← symMod_map _ il _ (hV huv), symMod_zero _ il (map_fil _ (hV huv)),
    ← PD.map_comp, RingHom.comp_assoc, ← step_trans, hx]
  exact zero_mem _
end Patch

variable [CharZero F]

/-- Rings for spreading the ordinary point, shrinking in tandem with patches. -/
structure Atlas (v : RZ F) where
  A : Patch v → Subalgebra ℚ F
  mono : Monotone A
  le (U : Patch v) : U.R ≤ (A U).toSubring
  eventually_A (x : F) : ∀ᶠ U in atTop, x ∈ A U

namespace Atlas

variable (H : Atlas v) {U V : Patch v}

abbrev map (U : Patch v) : U.R →+* H.A U := Subring.inclusion (H.le U)
abbrev final (U : Patch v) : H.A U →+* F := (H.A U).val.toRingHom
def step (h : U ≤ V) : H.A U →+* H.A V :=
  (Subalgebra.inclusion (H.mono h)).toRingHom

@[simp] lemma val_map (a : U.R) : (H.map U a : F) = a := rfl
lemma final_apply (a : H.A U) : H.final U a = a := rfl
@[simp] lemma val_step (h : U ≤ V) (a : H.A U) : (H.step h a : F) = a := rfl
lemma injective_final : Function.Injective (H.final U) := Subtype.val_injective
lemma final_step (h : U ≤ V) : (H.final V).comp (H.step h) = H.final U := rfl
lemma step_trans {W : Patch v} (h : U ≤ V) (k : V ≤ W) :
    H.step (h.trans k) = (H.step k).comp (H.step h) := rfl

def wide (v : RZ F) : Atlas v where
  A _ := ⊤
  mono _ _ _ := le_rfl
  le _ _ _ := trivial
  eventually_A _ := .of_forall fun _ => trivial

end Atlas

namespace Patch

/-- Rationalization, concretely inside F. -/
def rational (U : Patch v) : Subalgebra ℚ F where
  carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ x*n ∈ U.R}
  algebraMap_mem' q := ⟨q.den, q.den_ne_zero, by
    rw [← map_natCast (algebraMap ℚ F), ← map_mul, q.mul_den_eq_num, map_intCast]
    exact intCast_mem ..⟩
  mul_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    exact ⟨m*n, mul_ne_zero hm hn, by rw [Nat.cast_mul, mul_mul_mul_comm]; exact mul_mem hx hy⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m*n, mul_ne_zero hm hn, ?_⟩
    rw [Nat.cast_mul, add_mul, ← mul_assoc, mul_comm (m : F) n, ← mul_assoc]
    exact add_mem (mul_mem hx (natCast_mem ..)) (mul_mem hy (natCast_mem ..))

lemma mem_rational {U : Patch v} {x : F} :
    x ∈ U.rational ↔ ∃ n : ℕ, n ≠ 0 ∧ x*n ∈ U.R := Iff.rfl

end Patch

namespace Atlas

def Bounded (v : RZ F) : Prop :=
  ∀ x : F, ∃ n : ℕ, n ≠ 0 ∧ x*n ∈ v.ring

omit [CharZero F] in
lemma bounded_of_norm {K : Type*} [NormedField K]
    (σ : F →+* K) (hσ : ∀ x : F, x ∈ v.ring ↔ ‖σ x‖ ≤ 1)
    (p : ℕ) [NeZero p] (hp : ‖(p : K)‖ < 1) : Bounded v := by
  intro x
  by_cases hz : σ x = 0
  · exact ⟨1, one_ne_zero, (hσ _).mpr (by simp [hz])⟩
  have hx := norm_pos_iff.mpr hz
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hx) hp
  refine ⟨p^n, pow_ne_zero _ (NeZero.ne _), (hσ _).mpr ?_⟩
  rw [map_mul, map_natCast, Nat.cast_pow, norm_mul, norm_pow]
  exact (lt_div_iff₀' hx).mp hn |>.le

def narrow (hv : Bounded v) : Atlas v where
  A := Patch.rational
  mono := by
    rintro U V h x ⟨n, hn, hx⟩
    exact ⟨n, hn, Patch.mono h hx⟩
  le _ _ hx := ⟨1, one_ne_zero, by simpa⟩
  eventually_A x := by
    obtain ⟨n, hn, hx⟩ := hv x
    exact (Patch.eventually_R hx).mono fun U h => ⟨n, hn, h⟩

private lemma extend_loc {R A B : Type*} [CommRing R] [CommRing A] [Algebra ℚ A]
    [CommRing B] [Algebra ℚ B] (j : R →+* A) (f : R →+* B)
    (hi : Function.Injective j)
    (hd : ∀ a : A, ∃ n : ℕ, n ≠ 0 ∧ ∃ x, a*n = j x) :
    ∃ g : A →+* B, g.comp j = f := by
  let M : Submonoid R := {
    carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ x = n}
    one_mem' := ⟨1, one_ne_zero, by rw [Nat.cast_one]⟩
    mul_mem' := by
      rintro x y ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
      exact ⟨m*n, mul_ne_zero hm hn, (Nat.cast_mul ..).symm⟩
  }
  let := j.toAlgebra
  have : IsLocalization M A := by
    refine (isLocalization_iff ..).mpr ⟨?_, ?_, ?_⟩
    · intro x
      obtain ⟨n, hn, hx⟩ := x.property
      rw [hx, map_natCast, ← map_natCast (algebraMap ℚ _)]
      exact (Nat.cast_ne_zero.mpr hn).isUnit.map _
    · intro z
      obtain ⟨n, hn, x, h⟩ := hd z
      refine ⟨(x, ⟨↑n, n, hn, rfl⟩), ?_⟩
      change z * j ↑n = _
      rw [map_natCast]
      exact h
    · intro x y e
      have he := hi e
      exact ⟨1, by rw [he]⟩
  have hf (x : M) : IsUnit (f x) := by
    obtain ⟨n, hn, hx⟩ := x.property
    rw [hx, map_natCast, ← map_natCast (algebraMap ℚ _)]
    exact (Nat.cast_ne_zero.mpr hn).isUnit.map _
  exact ⟨IsLocalization.lift (S := A) hf, RingHom.ext (IsLocalization.lift_eq hf)⟩

lemma extend_narrow (hv : Bounded v) {U : Patch v} {B : Type*} [CommRing B] [Algebra ℚ B]
    (f : U.R →+* B) :
    ∃ g : (narrow hv).A U →+* B, g.comp ((narrow hv).map U) = f := by
  apply extend_loc
  · exact Subring.inclusion_injective _
  · intro z
    obtain ⟨n, hn, h⟩ := z.property
    exact ⟨n, hn, ⟨_, h⟩, Subtype.ext (congrArg ((z : F) * ·) (map_natCast ((narrow hv).final U) n))⟩

end Atlas

/-! ### Descending finite-type extensions from the final stage. -/

omit [CharZero F] in
private lemma eventually_factor {R S I : Type*} [CommRing R] [CommRing S]
    (W : I → Subring F) (l : Filter I)
    (f : R →+* S) (hf : f.FiniteType) (g : S →+* F)
    (h : ∀ᶠ i in l, ∀ x, g (f x) ∈ W i)
    (he : ∀ y, ∀ᶠ i in l, g y ∈ W i) :
    ∀ᶠ i in l, ∀ y, g y ∈ W i := by
  let := f.toAlgebra
  have : Algebra.FiniteType R S := hf
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := S)
  filter_upwards [h, (eventually_all_finset s).mpr (fun y _ => he y)] with i h ho y
  have hy : y ∈ Algebra.adjoin R (s : Set S) := by rw [hs]; trivial
  induction hy using Algebra.adjoin_induction with
  | mem y hy => exact ho y hy
  | algebraMap x => exact h x
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

variable {U : Patch v} {B : Type*} [CommRing B]

omit [CharZero F] in
lemma Patch.factor (f : U.R →+* B) (hf : f.FiniteType)
    (g : B →+* v.ring) (hg : g.comp f = U.final) :
    ∀ᶠ V : Patch v in atTop, ∀ h : U ≤ V,
      ∃ k : B →+* V.R, k.comp f = step h ∧ V.final.comp k = g := by
  have he := eventually_factor Patch.R atTop f hf (v.ring.subtype.comp g) (by
    filter_upwards [eventually_ge_atTop U] with V huv x
    change (g (f x) : F) ∈ _
    rw [← RingHom.comp_apply, hg]
    exact mono huv x.property) (fun y => eventually_R (g y).property)
  filter_upwards [he] with V h huv
  refine ⟨RingHom.codRestrict _ _ h, RingHom.ext fun x => injective_final ?_, rfl⟩
  exact DFunLike.congr_fun hg x

lemma Atlas.factor (H : Atlas v) (f : H.A U →+* B) (hf : f.FiniteType)
    (g : B →+* F) (hg : g.comp f = H.final U) :
    ∀ᶠ V : Patch v in atTop, ∀ h : U ≤ V,
      ∃ k : B →+* H.A V, k.comp f = H.step h ∧ (H.final V).comp k = g := by
  have he := eventually_factor (fun U => (H.A U).toSubring) atTop f hf g (by
    filter_upwards [eventually_ge_atTop U] with V huv x
    rw [← RingHom.comp_apply, hg]
    exact H.mono huv x.property) (fun y => H.eventually_A _)
  filter_upwards [he] with V h huv
  exact ⟨g.codRestrict _ h, RingHom.ext fun x => H.injective_final (DFunLike.congr_fun hg x), rfl⟩

end OAI.NumberTheory.Transcendence.Deep.Rel
