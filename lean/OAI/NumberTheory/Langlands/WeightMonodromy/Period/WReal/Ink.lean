module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal.Canvas
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WPeriod

/-!
# Testing Paint edge congruences via Canvas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal

open ArithmeticGeometry.Langlands

open FF TensorProduct

variable {E : Type} [Field E] [NumberField E]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {p : ℕ} [Fact p.Prime] {d : ℕ} (S : Sheet E G d)
variable [NormedAlgebra ℚ_[p] S.K]

variable (p) in
def zinc : ℤ_[p] →+* S.O :=
  ((algebraMap ℚ_[p] S.K).comp (algebraMap _ _)).codRestrict _ fun x => by
    change ‖algebraMap ℚ_[p] _ _‖ ≤ 1
    rw [norm_algebraMap']
    exact x.2

variable [Theory]

variable (p) in
abbrev stain : S.O →+* Canvas p S.K :=
  (coat p).comp S.ι

lemma dark_stain (s : ℝ) (a : S.O) : Dark s (stain p S a) 0 :=
  Dark.coat a.2

variable [WittData]

variable (p) in
def pour : (S.O ⊗[ℤ] AinfC p) →+* Canvas p S.K :=
  (Algebra.TensorProduct.lift (stain p S).toIntAlgHom
    ((dye S.K).comp tunnel).toIntAlgHom (fun _ _ => .all ..)).toRingHom

lemma pour_tmul (a : S.O) (b : AinfC p) :
    pour p S (a ⊗ₜ b) = a.val ⊗ₜ tunnel b := by
  simp [pour, stain, coat, dye]

variable {S}

abbrev ink : Paint p S →+* Canvas p S.K := (pour p S).comp Paint.adic

lemma ink_coeff (a : S.O) : ink (Paint.ofO p S a) = stain p S a := by
  rw [ink, RingHom.comp_apply, Paint.adic_ofO, pour_tmul, map_one]
  rfl

lemma ink_scalar (b : AinfC p) : ink (Paint.scalar S b) = dye S.K (tunnel b) := by
  rw [ink, RingHom.comp_apply, Paint.adic_scalar, pour_tmul]
  rfl

lemma ink_dark {s : ℝ} (hs : 0 < s) (x : Paint p S) : Dark s (ink x) 0 := by
  rw [ink, RingHom.comp_apply]
  induction Paint.adic x with
  | add _ _ hx hy => rw [map_add]; exact hx.add hy
  | tmul a b =>
    rw [pour_tmul]
    exact Dark.tmul a.2 (Adic.high_zero_iff.mpr (B.gauss_ofWitt_le hs b))

lemma ink_map (x : Paint p S) (f : AinfC p →+* AinfC p)
    (g : RingB p →ₐ[ℚ_[p]] RingB p)
    (hg : ∀ b, g (tunnel b) = tunnel (f b)) :
    ink (Paint.map S f x) = shift g (ink x) := by
  simp only [ink, RingHom.comp_apply, Paint.adic_map]
  induction Paint.adic x with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul => rw [Paint.adicMap_tmul, pour_tmul, pour_tmul, shift_tmul, hg]

variable (S)

variable (p) in
def tooth (i : I p S.K) : S.O := ⟨basis p S.K i, basis_norm ..⟩

omit [Theory] [WittData] [NormedAlgebra ℚ_[p] S.K] in
private lemma balance_aux {R : Type} [CommRing R] (f g : ℤ_[p] →+* R)
    (x : ℤ_[p]) (h : ℕ) :
    (p:R) ^ h ∣ f x - g x := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (x.appr_spec h)
  rw [sub_eq_iff_eq_add.mp hb]
  simp only [map_add, map_mul, map_pow, map_natCast, add_sub_add_right_eq_sub, ← mul_sub]
  exact dvd_mul_right ..

omit [Theory] [WittData] in
private lemma balance (a : S.O) (b : AinfC p) (x : ℤ_[p]) (h : ℕ) :
    (p : S.O ⊗[ℤ] AinfC p) ^ h ∣
      (zinc p S x * a) ⊗ₜ b - a ⊗ₜ (algebraMap _ _ x * b) := by
  let f : ℤ_[p] →+* S.O ⊗[ℤ] AinfC p :=
    (Algebra.TensorProduct.includeLeft (S := ℤ)).toRingHom.comp (zinc p S)
  let g : ℤ_[p] →+* S.O ⊗[ℤ] AinfC p :=
    Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap _ _)
  simpa [f, g, sub_mul] using dvd_mul_of_dvd_left (balance_aux f g x h) (a ⊗ₜ[ℤ] b)

private lemma expand (x : S.O ⊗[ℤ] AinfC p) (h : ℕ) :
    ∃ w : I p S.K → AinfC p,
      (∀ i, tunnel (w i) = coord i (pour p S x)) ∧
      (p : S.O ⊗[ℤ] AinfC p) ^ h ∣ x - ∑ i, tooth p S i ⊗ₜ w i := by
  induction x with
  | add a b hx hy =>
    obtain ⟨w, h1, h2⟩ := hx
    obtain ⟨v, h3, h4⟩ := hy
    refine ⟨fun i => w i + v i, fun i => by rw [map_add, map_add, map_add, h1, h3], ?_⟩
    simp only [tmul_add, Finset.sum_add_distrib, add_sub_add_comm a b]
    exact dvd_add h2 h4
  | tmul a b =>
    let c (i) : ℤ_[p] := ⟨(basis p S.K).coord i a, basis_coord p S.K i a.2⟩
    have ha : ∑ i, zinc p S (c i) * tooth p S i = a := by
      apply Subtype.ext
      change S.ι _ = a.val
      simp only [map_sum, map_mul]
      simpa only [Algebra.smul_def] using! (basis p S.K).sum_repr a
    refine ⟨fun i => algebraMap _ _ (c i) * b, fun i => ?_, ?_⟩
    · rw [map_mul, tunnel, B.ofWitt_algebraMap, pour_tmul, coord_tmul, Algebra.smul_def]
    · rw [← ha, sum_tmul, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun i _ => balance S _ _ _ _

variable {S} {h : ℕ}

lemma ink_detect {x y : Paint p S} (ha : Paint.away x = 0)
    (he : (p : Paint p S) ^ h ∣ x - y)
    (hy : Dark (rad h) (ink y) (precision h)) :
    ∃ a b, x = Paint.barrier p S * a + p ^ h * b := by
  obtain ⟨w, hw, b, hb⟩ := expand S (Paint.adic y) h
  choose u v hv using fun i => detect (a := w i) (h := h) (by rw [hw]; exact hy i)
  obtain ⟨c, hc⟩ := he
  have hc' := congrArg Paint.adic (sub_eq_iff_eq_add.mp hc)
  rw [map_add, map_mul, map_pow, map_natCast, sub_eq_iff_eq_add.mp hb] at hc'
  refine ⟨Paint.pair 0 (∑ i, tooth p S i ⊗ₜ u i),
    Paint.pair 0 (Paint.adic c + b + ∑ i, tooth p S i ⊗ₜ v i),
    Paint.ext (by simp [ha]) ?_⟩
  rw [hc', map_add, map_mul, map_mul, map_pow, map_natCast, Paint.adic_pair,
    Paint.adic_pair, Paint.barrier, Paint.adic_scalar, mul_add _ (_ + b), mul_add,
    Finset.mul_sum, Finset.mul_sum]
  have hp : (p : S.O ⊗[ℤ] AinfC p) ^ h = (1 : S.O) ⊗ₜ[ℤ] (p ^ h : AinfC p) := by
    change _ = Algebra.TensorProduct.includeRight (p ^ h : AinfC p)
    rw [map_pow, map_natCast]
  simp_rw [hv, hp, tmul_add, Finset.sum_add_distrib, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  abel

/-- Tether a paint to a canvas: after allowing p ^ h changes,
they agree to the needed precision. The p ^ h allowance
is used for replacing the Kummer coordinate by a nat. -/
def Link (h : ℕ) (x : Paint p S) (u : Canvas p S.K) : Prop :=
  ∃ y, (p : Paint p S) ^ h ∣ x - y ∧
    Dark (rad h) (ink y - u) (precision h)

namespace Link
variable {x y : Paint p S} {u v : Canvas p S.K}

lemma exact_of (e : ink x = u) : Link h x u :=
  ⟨x, by simp, by rw [e, sub_self]; exact Dark.zero⟩

lemma zero : Link h (0 : Paint p S) 0 := exact_of (map_zero _)
lemma one : Link h (1 : Paint p S) 1 := exact_of (map_one _)
lemma stain (a : S.O) : Link h (Paint.ofO p S a) (stain p S a) := exact_of (ink_coeff a)

lemma add (hx : Link h x u) (hy : Link h y v) : Link h (x + y) (u + v) := by
  obtain ⟨a, e, h⟩ := hx
  obtain ⟨b, f, g⟩ := hy
  refine ⟨a + b, by rw [add_sub_add_comm]; exact dvd_add e f, ?_⟩
  rw [map_add, add_sub_add_comm]
  exact h.add g

lemma sub (hx : Link h x u) (hy : Link h y v) : Link h (x - y) (u - v) := by
  obtain ⟨a, e, h⟩ := hx
  obtain ⟨b, f, g⟩ := hy
  refine ⟨a - b, by rw [sub_sub_sub_comm]; exact dvd_sub e f, ?_⟩
  rw [map_sub, sub_sub_sub_comm]
  exact h.sub g

lemma sum {ι : Type*} {t : Finset ι} {f : ι → Paint p S} {g : ι → Canvas p S.K}
    (hf : ∀ i ∈ t, Link h (f i) (g i)) :
    Link h (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma mul (hx : Link h x u) (hy : Link h y v) : Link h (x * y) (u * v) := by
  obtain ⟨a, e, hx⟩ := hx
  obtain ⟨b, f, hy⟩ := hy
  refine ⟨a * b, ?_, ?_⟩
  · rw [show x * y - a * b=(x - a) * y + a * (y - b) by ring]
    exact dvd_add (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_right f _)
  have hs := zero_lt_one.trans_le (rad_one h)
  have hv : Dark (rad h) v 0 := by
    simpa using (ink_dark hs b).sub (hy.mono (by unfold precision; positivity))
  rw [map_mul, show ink a * ink b - u * v = (ink a - u) * v + ink a * (ink b - v) by ring]
  exact Dark.add (by simpa using hx.mul hv) (by simpa using (ink_dark hs a).mul hy)

lemma pow (hx : Link h x u) (n : ℕ) : Link h (x ^ n) (u ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hx

lemma scalar {x : RingB p} {a : AinfC p} (ha : Draft h x a) :
    Link h (Paint.scalar S a) (dye S.K x) :=
  ⟨_, show _ ∣ _ - Paint.scalar S a from by simp, by
    rw [ink_scalar, ← map_sub]
    exact Dark.dye ha.high⟩

lemma kum {n : ℕ} {a : ℤ_[p]} (ha : (p:ℤ_[p]) ^ h ∣ n - a) :
    Link h (n : Paint p S) (WReal.stain p S (zinc p S a)) := by
  refine ⟨Paint.ofO p S (zinc p S a), ?_, ?_⟩
  · simpa only [map_pow, map_natCast, map_sub] using map_dvd (Paint.ofO p S) (map_dvd (zinc p S) ha)
  · rw [ink_coeff, sub_self]; exact Dark.zero

lemma trans (hx : Link h x u) (hu : Dark (rad h) (u - v) (precision h)) :
    Link h x v := by
  obtain ⟨a, e, g⟩ := hx
  exact ⟨a, e, by simpa using g.add hu⟩

lemma map (hx : Link h x u) (f : AinfC p →+* AinfC p)
    (g : RingB p →ₐ[ℚ_[p]] RingB p)
    (hg : ∀ b, g (tunnel b) = tunnel (f b))
    (hr : ∀ z d, Adic.High (rad h) z d → Adic.High (rad h) (g z) d) :
    Link h (Paint.map S f x) (shift g u) := by
  obtain ⟨a, e, v⟩ := hx
  refine ⟨Paint.map S f a, by simpa using map_dvd (Paint.map S f) e, ?_⟩
  rw [ink_map _ f g hg, ← map_sub]
  intro i
  rw [coord_shift]
  exact hr _ _ (v i)

lemma exists_link (hu : Dark 1 u 1) (h : ℕ) :
    ∃ x : Paint p S, Link h x u ∧ Paint.away x = 0 := by
  choose a ha using fun i => exists_draft (hu i) h
  refine ⟨∑ i, Paint.ofO p S (tooth p S i) * Paint.scalar S (a i), ?_, by simp⟩
  rw [← decompose u]
  refine sum fun i _ => ?_
  have hh := (stain (tooth p S i)).mul (scalar (ha i))
  change Link _ _ ((_ ⊗ₜ 1) * (1 ⊗ₜ _)) at hh
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at hh
  exact hh

end Link
end OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal
