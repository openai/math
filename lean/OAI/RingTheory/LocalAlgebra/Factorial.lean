module

public import OAI.RingTheory.LocalAlgebra.RegularSmooth
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Regular local rings of positive characteristic are UFDs

We show flatness of Frobenius, inducting on dimension and using a local
flatness criterion proved here by a lifting argument. Then we prove factoriality
by applying Frobenius to colon ideals. Over a perfect field this also
gives factoriality of formally smooth local algebras essentially of finite type.

## Outline of the flatness criterion

For `R → S`, assume flatness mod `x ∈ R` and `y ∈ S`, where `x` maps to `y^q`.
Consider the flatness obstruction, the kernel of multiplication on `S ⊗ I` for
an ideal `I`. We show every kernel element comes by multiplication by `x` from
a kernel element for `(I : x)`. Indeed, flatness modulo `x` and `y` shows
it comes from such a tensor up to error divisible by `y`; we iterate through
`q` layers, using regularity of `y`. This clears the error since `x` maps
to `y^q`. Noetherian induction (and Nakayama when the colon does not strictly
enlarge `I`) finishes.

In the Frobenius application the quotient by `x` (and `y`) is again regular
local, so the theorem yields an induction on dimension.
-/

public section

open IsLocalRing

namespace OAI.RingTheory.LocalAlgebra

private lemma flat_relation {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    {f : R →+* S} (hf : f.Flat)
    (a : ι → R) (b : ι → S) (h : ∑ i, f (a i) * b i = 0) :
    ∃ (n : ℕ) (c : ι → Fin n → R) (d : Fin n → S),
      (∀ i, b i = ∑ j, f (c i j) * d j) ∧ ∀ j, ∑ i, c i j * a i = 0 := by
  let := f.toAlgebra
  have : Module.Flat R S := hf
  have : ∑ i, a i • b i = 0 := h
  obtain ⟨n, c, d, he, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero this
  refine ⟨n, c, d, he, fun j => ?_⟩
  simp_rw [show ∀ i, c i j * a i = a i * c i j from fun i => mul_comm _ _]
  exact hz j

namespace FlatLift

open TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private noncomputable def multiplyTensor (I : Ideal R) : S ⊗[R] I →ₗ[S] S :=
  (AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ I.subtype.baseChange S

private lemma multiplyTensor_tmul (I : Ideal R) (s : S) (a : I) :
    multiplyTensor I (s ⊗ₜ[R] a) = algebraMap R S a * s := by
  rw [multiplyTensor, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
    AlgebraTensorModule.rid_tmul, Algebra.smul_def]
  rfl

section

variable {x : R} {y : S} {I J : Ideal R}
variable (u : J →ₗ[R] I)

private lemma multiplyTensor_baseChange (hu : ∀ a : J, (u a : R) = x * a)
    (w : S ⊗[R] J) :
    multiplyTensor I (u.baseChange S w) = algebraMap R S x * multiplyTensor J w := by
  induction w with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
  | tmul a b =>
    rw [LinearMap.baseChange_tmul, multiplyTensor_tmul, multiplyTensor_tmul, hu, map_mul, mul_assoc]

variable (g : R ⧸ Ideal.span {x} →+* S ⧸ Ideal.span {y})
variable (hg : ∀ a : R,
  g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap R S a))
variable (hflat : g.Flat)
include hg hflat

/-- Lift a relation mod `y` on a tuple coming from `R` to a combination of relations
mod `x`, up to error divisible by `y`. -/
private lemma lift_relation {ι : Type*} [Fintype ι] (a : ι → R) (b : ι → S)
    (h : y ∣ ∑ i, algebraMap R S (a i) * b i) :
    ∃ (n : ℕ) (c : ι → Fin n → R) (d : Fin n → S) (e : ι → S),
      (∀ i, b i = (∑ j, c i j • d j) + y • e i) ∧ ∀ j, x ∣ ∑ i, c i j * a i := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sum] at h
  simp_rw [map_mul, ← hg] at h
  obtain ⟨n, c', d', he, hz⟩ := flat_relation hflat _ _ h
  choose c hc using fun i j => Ideal.Quotient.mk_surjective (c' i j)
  choose d hd using fun j => Ideal.Quotient.mk_surjective (d' j)
  simp_rw [← hc, ← hd, hg, ← map_mul, ← map_sum,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton] at he
  choose e he using he
  refine ⟨n, c, d, e, ?_, ?_⟩
  · simp_rw [smul_eq_mul, Algebra.smul_def]
    exact fun i => sub_eq_iff_eq_add'.mp (he i)
  · simp_rw [← hc, ← map_mul, ← map_sum, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hz
    exact hz

variable (hsurj : ∀ a : I, x ∣ (a : R) → ∃ b : J, u b = a)
include hsurj

private lemma lift_sum_mod {ι : Type*} [Fintype ι] (a : ι → I) (b : ι → S)
    (h : y ∣ multiplyTensor I (∑ i, b i ⊗ₜ[R] a i)) :
    ∃ v w, (∑ i, b i ⊗ₜ[R] a i) = u.baseChange S v + y • w := by
  simp_rw [map_sum, multiplyTensor_tmul] at h
  obtain ⟨n, c, d, e, he, hz⟩ := lift_relation g hg hflat _ _ h
  choose z hz using fun j => hsurj (∑ i, c i j • a i) (by rw [Submodule.coe_sum]; exact hz j)
  refine ⟨∑ j, d j ⊗ₜ[R] z j, ∑ i, e i ⊗ₜ[R] a i, ?_⟩
  simp_rw [he, add_tmul, Finset.sum_add_distrib, map_sum, sum_tmul,
    LinearMap.baseChange_tmul, hz, tmul_sum, ← smul_tmul, Finset.smul_sum, smul_tmul']
  rw [Finset.sum_comm]

private lemma lift_mod (w₀ : S ⊗[R] I) (h : y ∣ multiplyTensor I w₀) :
    ∃ v w, w₀ = u.baseChange S v + y • w := by
  obtain ⟨t, e⟩ := TensorProduct.exists_finset w₀
  rw [← Finset.sum_attach] at e
  subst w₀
  exact lift_sum_mod u g hg hflat hsurj (fun i : ↥t => i.1.2) (fun i => i.1.1) h

variable (hu : ∀ a : J, (u a : R) = x * a) (hy : IsRegular y)
include hu hy

/-- Iterate the lifting. The error term still has highly divisible image since all
terms removed have image divisible by the image of `x`. -/
private lemma lift_mod_pow (n : ℕ) (hx : y ^ n ∣ algebraMap R S x)
    (w₀ : S ⊗[R] I) (h : y ^ n ∣ multiplyTensor I w₀) :
    ∃ v w, w₀ = u.baseChange S v + y ^ n • w := by
  induction n generalizing w₀ with
  | zero => exact ⟨0, w₀, by simp⟩
  | succ n ih =>
    rw [pow_succ'] at hx h ⊢
    obtain ⟨v, w, rfl⟩ := lift_mod u g hg hflat hsurj w₀ (dvd_of_mul_right_dvd h)
    rw [map_add, multiplyTensor_baseChange u hu, map_smul, smul_eq_mul,
      dvd_add_right (dvd_mul_of_dvd_left hx _)] at h
    obtain ⟨a, ha⟩ := h
    rw [mul_assoc] at ha
    obtain ⟨v', w', rfl⟩ := ih (dvd_of_mul_left_dvd hx) w ⟨a, hy.left ha⟩
    exact ⟨v + y • v', w', by rw [smul_add, map_add, map_smul, mul_smul, add_assoc]⟩

variable (hij : I ≤ J)

omit hg hflat hsurj hy in
private lemma scalar_map (w : S ⊗[R] I) :
    algebraMap R S x • w = u.baseChange S ((Submodule.inclusion hij).baseChange S w) := by
  induction w with
  | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb]
  | tmul a b =>
    have h : u (Submodule.inclusion hij b) = x • b := Subtype.ext (hu _)
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h, tmul_smul,
      IsScalarTower.algebraMap_smul]

variable {q : ℕ} (hx : algebraMap R S x = y ^ q)
include hij hx

/-- A kernel element lifts to a kernel element on the colon ideal. -/
private lemma kernel_lift (w₀ : S ⊗[R] I) (h : multiplyTensor I w₀ = 0) :
    ∃ v, multiplyTensor J v = 0 ∧ w₀ = u.baseChange S v := by
  obtain ⟨v, w, e⟩ := lift_mod_pow u g hg hflat hsurj hu hy q (dvd_of_eq hx.symm) w₀
    (h.symm ▸ dvd_zero _)
  rw [← hx, scalar_map u hu hij, ← map_add] at e
  refine ⟨_, ?_, e⟩
  rw [e, multiplyTensor_baseChange u hu, hx] at h
  exact (hy.pow q).left (h.trans (mul_zero _).symm)

private lemma kernel_zero_step [IsNoetherianRing R] [IsNoetherianRing S]
    (hm : algebraMap R S x ∈ (⊥ : Ideal S).jacobson)
    (ih : I < J → (multiplyTensor (S := S) J).ker = ⊥) :
    (multiplyTensor (S := S) I).ker = ⊥ := by
  rcases hij.lt_or_eq with h | h
  · rw [eq_bot_iff]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := kernel_lift u g hg hflat hsurj hu hy hij hx w hw
    rw [← LinearMap.mem_ker, ih h, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact zero_mem _
  · subst J
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
      (IsNoetherian.noetherian _) ?_ le_rfl
    intro w hw
    obtain ⟨v, hv, rfl⟩ := kernel_lift u g hg hflat hsurj hu hy hij hx w hw
    have e := scalar_map u hu hij v
    rw [show Submodule.inclusion hij = LinearMap.id from rfl,
      LinearMap.baseChange_id, LinearMap.id_apply] at e
    rw [← e]
    exact Submodule.smul_mem_smul hm hv

end

end FlatLift

open FlatLift TensorProduct in
/-- A lifting criterion for flatness: suppose `x` maps to `y^q` in the Jacobson
radical, `y` is regular, and flatness holds modulo `x` and `y`. Then flatness lifts. -/
lemma flat_of_flat_quotient {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) {x : R} {y : S} {q : ℕ} (hx : f x = y ^ q)
    (hm : f x ∈ (⊥ : Ideal S).jacobson) (hy : IsRegular y)
    (g : R ⧸ Ideal.span {x} →+* S ⧸ Ideal.span {y})
    (hg : ∀ a, g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a))
    (hflat : g.Flat) : f.Flat := by
  let := f.toAlgebra
  change Module.Flat R S
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  suffices h : (multiplyTensor (S := S) I).ker = ⊥ by
    intro a b hab
    apply LinearMap.ker_eq_bot.mp h
    exact congrArg (AlgebraTensorModule.rid R S S) hab
  -- Noetherian induction with the ideal (I : x)
  have wf : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) :=
    IsNoetherian.wf inferInstance
  induction I using wf.induction with
  | h I ih =>
    let J := Submodule.comap (LinearMap.mulLeft R x) I
    let u : J →ₗ[R] I := (LinearMap.mulLeft R x).restrict (fun _ h => h)
    have hij : I ≤ J := fun _ h => I.mul_mem_left x h
    refine kernel_zero_step u g hg hflat ?_ (fun _ => rfl) hy hij hx hm (ih J)
    rintro ⟨a, ha⟩ ha'
    change x ∣ a at ha'
    obtain ⟨b, rfl⟩ := ha'
    exact ⟨⟨b, ha⟩, rfl⟩

/-- The easy direction of Kunz's theorem: the Frobenius (or iterate)
on a regular local ring is flat. -/
lemma flat_of_pow {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (f : R →+* R) {q : ℕ} (hq : 0 < q) (hf : ∀ a, f a = a ^ q) : f.Flat := by
  induction he : embeddingDim R using Nat.strong_induction_on generalizing R with
  | h n ih =>
    rcases Nat.eq_zero_or_pos (embeddingDim R) with h | h
    · exact RingHom.Flat.of_isField (finrank_cotangentSpace_eq_zero_iff.mp h) f
    obtain ⟨z, hz, -⟩ := exists_partialParameters_span_maximalIdeal R
    let i : Fin (embeddingDim R) := ⟨0, h⟩
    let x := z i
    obtain ⟨_, he'⟩ := regular_quotient_singleton (hz.mem i) (hz.notMem_sq i)
    have := regular_isDomain R
    have hstable (I : Ideal R) : I ≤ I.comap f := by
      intro a ha
      rw [Ideal.mem_comap, hf]
      exact I.pow_mem_of_mem ha q hq
    let I := Ideal.span {x}
    let g := Ideal.quotientMap I f (hstable I)
    refine flat_of_flat_quotient f (hf x) ?_ (IsRegular.of_ne_zero (hz.ne_zero i)) g (fun _ => rfl) ?_
    · rw [jacobson_eq_maximalIdeal _ bot_ne_top]
      exact hstable _ (hz.mem i)
    · refine ih _ ?_ g ?_ rfl
      · dsimp only [I, x]
        omega
      · intro a
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.Quotient.mk _ (f a) = _
        rw [hf, map_pow]

lemma mem_map_colon_of_flat {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.Flat) {I : Ideal R} {x : R} {y : S}
    (h : f x * y ∈ I.map f) :
    y ∈ (I.colon {x}).map f := by
  change f x * y ∈ Submodule.span S (f '' I) at h
  obtain ⟨t, ht, b, hb⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp h
  have hsum : ∑ i : t, f (i : R) * (-b i) = -(f x * y) := by
    rw [← hb, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_neg, smul_eq_mul, mul_comm (b i)]
  obtain ⟨n, c, d, he, hz⟩ := flat_relation hf
    (fun i : Option t => i.elim x (↑·)) (fun i => i.elim y (fun j => -b j))
    (by rw [Fintype.sum_option]; exact add_eq_zero_iff_neg_eq.mpr hsum.symm)
  rw [show y = _ from he none]
  refine sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f ?_)
  specialize hz j
  simp only [Fintype.sum_option, Option.elim] at hz
  rw [Submodule.mem_colon_singleton, smul_eq_mul,
    add_eq_zero_iff_eq_neg.mp hz]
  exact neg_mem (sum_mem fun i _ => I.mul_mem_left _ (ht i.2))

lemma mem_of_mem_maximalIdeal_pow_sup {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {I : Ideal R} {y : R} (h : ∀ n : ℕ, y ∈ maximalIdeal R ^ n ⊔ I) : y ∈ I := by
  by_cases hi : I = ⊤
  · simp [hi]
  have := Ideal.Quotient.nontrivial_iff.mpr hi
  have hs := Ideal.Quotient.mk_surjective (I := I)
  have := of_surjective' _ hs
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal (R ⧸ I)).ne_top,
    Ideal.mem_iInf]
  intro n
  rw [← map_maximalIdeal_of_surjective _ hs, ← Ideal.map_pow, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective' _ hs, Ideal.mk_ker]
  exact h n

section

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

/-- If `x,y` belong to the colon ideal `I = ((a) : b)`, then
`x^(q - 1)y` lies in the q-th Frobenius power of `I`, by flatness. Writing
`I = J + (x)` with `J` strictly smaller captures `y` in `(x)` up to a q-th order error. -/
private lemma mem_pow_sup_span_of_mem_colon {f : R →+* R} {q : ℕ} (hq : 0 < q) (hf : ∀ a, f a = a ^ q)
    {a b x y : R} {J : Ideal R}
    (hi : (Ideal.span {a}).colon {b} = J ⊔ Ideal.span {x}) (hx : x ∉ J)
    (hy : y ∈ (Ideal.span {a}).colon {b}) :
    y ∈ maximalIdeal R ^ q ⊔ Ideal.span {x} := by
  have hflat := flat_of_pow f hq hf
  have hx' : x ∈ (Ideal.span {a}).colon {b} :=
    hi.symm ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
  rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton] at hx' hy
  have ht : x ^ (q - 1) * y ∈ ((Ideal.span {a}).colon {b}).map f := by
    apply mem_map_colon_of_flat hflat
    rw [Ideal.map_span, Set.image_singleton, hf, hf, Ideal.mem_span_singleton]
    have hd := mul_dvd_mul (pow_dvd_pow_of_dvd hx' (q - 1)) hy
    rw [← pow_succ, Nat.sub_add_cancel hq, mul_pow] at hd
    convert hd using 1
    rw [← pow_sub_mul_pow b (show 1 ≤ q by omega), pow_one]
    ac_rfl
  rw [hi, Ideal.map_sup, Ideal.map_span, Set.image_singleton] at ht
  obtain ⟨s, hs, t, ht, e⟩ := Submodule.mem_sup.mp ht
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ht
  have hmem : f x * (y - x * c) ∈ J.map f := by
    have he : f x * y = x * (s + f x * c) := by
      rw [e, ← mul_assoc x, ← pow_succ', Nat.sub_add_cancel hq, hf]
    rw [mul_sub, he, mul_add, mul_left_comm x (f x), add_sub_cancel_right]
    exact Ideal.mul_mem_left _ _ hs
  have hj : J.colon {x} ≤ maximalIdeal R := by
    apply le_maximalIdeal
    intro h
    have : (1 : R) ∈ J.colon {x} := h.symm ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, one_smul] at this
    exact hx this
  have hmap : (J.colon {x}).map f ≤ maximalIdeal R ^ q := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap, hf]
    exact Ideal.pow_mem_pow (hj hz) _
  exact Submodule.mem_sup.mpr ⟨_, hmap (mem_map_colon_of_flat hflat hmem), _,
    Ideal.mem_span_singleton.mpr (dvd_mul_right x c), sub_add_cancel y (x * c)⟩

private lemma exists_span_colon (p : ℕ) [Fact p.Prime] [CharP R p] (a b : R) :
    ∃ x : R, (Ideal.span {a}).colon {b} = Ideal.span {x} := by
  let I := (Ideal.span {a}).colon {b}
  change ∃ _, I = _
  rcases (bot_le (a := I)).eq_or_lt with h | h
  · exact ⟨0, by simp [← h]⟩
  have wf : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) :=
    IsNoetherian.wf inferInstance
  obtain ⟨J, hj, hmax⟩ := wf.has_min {J | J < I} ⟨_, h⟩
  obtain ⟨hle, x, hx, hx'⟩ := SetLike.lt_iff_le_and_exists.mp (show J < I from hj)
  have hxi := I.span_singleton_le_iff_mem.mpr hx
  have hi : J ⊔ Ideal.span {x} = I := by
    refine (sup_le hle hxi).eq_or_lt.resolve_right fun ht => hmax _ ht ?_
    exact SetLike.lt_iff_le_and_exists.mpr
      ⟨le_sup_left, x, Ideal.mem_sup_right (Ideal.mem_span_singleton_self x), hx'⟩
  refine ⟨x, le_antisymm ?_ hxi⟩
  intro y hy
  refine mem_of_mem_maximalIdeal_pow_sup fun n => ?_
  have hn : n < p ^ n := Nat.lt_pow_self (Fact.out (p := p.Prime)).one_lt
  have hle' : maximalIdeal R ^ (p ^ n) ⊔ Ideal.span {x} ≤ maximalIdeal R ^ n ⊔ Ideal.span {x} :=
    sup_le_sup (Ideal.pow_le_pow_right hn.le) le_rfl
  exact hle' (mem_pow_sup_span_of_mem_colon (lt_of_le_of_lt (Nat.zero_le _) hn) (iterateFrobenius_def p n)
    hi.symm hx' hy)

end

/-- Regular local rings of positive characteristic are UFDs. -/
theorem uniqueFactorizationMonoid_of_regular (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] : UniqueFactorizationMonoid R := by
  have := regular_isDomain R
  constructor
  intro a
  refine ⟨fun ha => ⟨ha.ne_zero, ha.not_isUnit, ?_⟩, Prime.irreducible⟩
  intro c b h
  obtain ⟨x, e⟩ := exists_span_colon p a b
  have dvd (z : R) : x ∣ z ↔ a ∣ z * b := by
    rw [← Ideal.mem_span_singleton, ← e, Submodule.mem_colon_singleton, smul_eq_mul,
      Ideal.mem_span_singleton]
  obtain ⟨y, hy⟩ := (dvd a).mpr (dvd_mul_right a b)
  rcases ha.isUnit_or_isUnit hy with h' | h'
  · right
    simpa using (dvd 1).mp h'.dvd
  · left
    have : a ∣ x := by
      rw [hy]
      simpa using mul_dvd_mul (dvd_refl x) (h'.dvd (a := 1))
    exact this.trans ((dvd c).mpr h)

/-- A formally smooth local algebra essentially of finite type over a perfect field
of positive characteristic has unique factorization. -/
theorem factorial_of_formallySmooth (k R : Type*) [Field k] [PerfectField k]
    [Fact (ringChar k).Prime] [CommRing R] [Algebra k R] [IsLocalRing R]
    [Algebra.EssFiniteType k R] (h : Algebra.FormallySmooth k R) :
    UniqueFactorizationMonoid R := by
  have := charP_of_injective_algebraMap (algebraMap k R).injective (ringChar k)
  have := (regular_iff_formallySmooth k R).mpr h
  exact uniqueFactorizationMonoid_of_regular R (ringChar k)

end OAI.RingTheory.LocalAlgebra
