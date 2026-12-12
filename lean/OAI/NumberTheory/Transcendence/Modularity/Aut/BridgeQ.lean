module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Series

/-!
# Rational-index Fourier coefficients

`Q r f` is the coefficient of `q^r` in `f`, well-defined on the subalgebra
`Regular` of functions on the upper half-plane admitting convergent
q-expansions in nonnegative powers of `q^(1/N)` for some positive N.
Outside this subalgebra, Q is extended by linearity.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane Function.Periodic

namespace OAI.NumberTheory.Transcendence.Modularity
open MixedTate.Modular

/-- Width-N q-expansion, including positivity of N. -/
structure Width (N : ℕ) (f : ℍ → ℂ) : Prop where
  pos : 0 < N
  exists_hasQ : ∃ c, HasQ N f c

/-- Admitting q-expansion. -/
def Regular (f : ℍ → ℂ) : Prop := ∃ N, Width N f

/-- q-expansion with coefficients `a`, supported on `{n/N | n : ℕ}`. -/
structure Expansion (N : ℕ) (f : ℍ → ℂ) (a : ℚ → ℂ) : Prop where
  pos : 0 < N
  support {r} : a r ≠ 0 → ∃ n : ℕ, r = n / N
  hasSum (z : ℍ) :
    HasSum (fun r : ℚ => a r * Complex.exp (2 * Real.pi * Complex.I * r * z)) (f z)

variable {f g : ℍ → ℂ} {N M : ℕ} {a b : ℚ → ℂ} {c d : ℕ → ℂ} {r : ℚ}

namespace Expansion

private theorem inj (h : 0 < N) :
    Function.Injective (fun n : ℕ => (n : ℚ) / N) := by
  intro n m e
  simpa using (div_left_inj' (show (N:ℚ) ≠ 0 from by positivity)).mp e

theorem iff_hasQ (h : 0 < N) (hs : ∀ r, a r ≠ 0 → ∃ n : ℕ, r = n / N) :
    Expansion N f a ↔ HasQ N f (fun n => a (n / N)) := by
  have H (z : ℍ) :
      HasSum (fun r : ℚ => a r * Complex.exp (2 * Real.pi * Complex.I * r * z)) (f z) ↔
      HasSum (fun n : ℕ => a (n / N) * qParam N z ^ n) (f z) := by
    rw [← (inj h).hasSum_iff]
    · simp only [Function.comp_def, qParam, ← Complex.exp_nat_mul]
      push_cast
      refine iff_of_eq (congrArg (HasSum · (f z)) (funext fun n => ?_))
      ring_nf
    · intro r hr
      have : a r = 0 := by
        by_contra ne
        obtain ⟨n,rfl⟩ := hs r ne
        exact hr ⟨n,rfl⟩
      rw [this, zero_mul]
  exact ⟨fun e z => (H z).mp (e.hasSum z),
    fun e => ⟨h, hs _, fun z => (H z).mpr (e z)⟩⟩

theorem hasQ (h : Expansion N f a) : HasQ N f (fun n => a (n / N)) :=
  (iff_hasQ h.pos (fun _ => h.support)).mp h

theorem width (h : Expansion N f a) : Width N f :=
  ⟨h.pos, _, h.hasQ⟩

theorem widen (e : Expansion N f a) (h : N ∣ M) (hM : 0 < M) : Expansion M f a := by
  refine ⟨hM, fun {r} ne => ?_, e.hasSum⟩
  obtain ⟨n,rfl⟩ := e.support ne
  obtain ⟨k,rfl⟩ := h
  refine ⟨n*k, ?_⟩
  have hk : 0 < k := Nat.pos_of_mul_pos_left hM
  rw [Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (by positivity : (k:ℚ) ≠ 0)]

theorem unique (e : Expansion N f a) (e' : Expansion M f b) : a = b := by
  let p := (e.widen (dvd_mul_right N M) (mul_pos e.pos e'.pos))
  let q := (e'.widen (dvd_mul_left M N) (mul_pos e.pos e'.pos))
  funext r
  by_cases h : ∃ n : ℕ, r = n / ((N*M:ℕ) : ℚ)
  · obtain ⟨n,rfl⟩ := h
    exact p.hasQ.unique q.hasQ (Nat.cast_pos.mpr p.pos) n
  · exact (not_ne_iff.mp (h ∘ p.support)).trans (not_ne_iff.mp (h ∘ q.support)).symm

end Expansion

namespace Width

theorem regular (h : Width N f) : Regular f := ⟨_, h⟩

theorem exists_expansion (h : Width N f) : ∃ a, Expansion N f a := by
  obtain ⟨c,hc⟩ := h.exists_hasQ
  refine ⟨Function.extend (fun n : ℕ => (n:ℚ)/N) c (fun _ => 0),
    (Expansion.iff_hasQ h.pos ?_).mpr ?_⟩
  · intro r ne
    by_contra ns
    exact ne (Function.extend_apply' c (fun _ => 0) r (by rintro ⟨n,rfl⟩; exact ns ⟨n,rfl⟩))
  · exact hc.congr fun n => ((Expansion.inj h.pos).extend_apply _ _ n).symm

theorem widen (e : Width N f) (h : N ∣ M) (hM : 0 < M) : Width M f := by
  obtain ⟨_,e⟩ := e.exists_expansion
  exact (e.widen h hM).width

end Width

namespace Expansion

theorem add (e : Expansion N f a) (e' : Expansion N g b) :
    Expansion N (f+g) (a+b) := by
  refine ⟨e.pos, fun {r} ne => ?_, fun z => ?_⟩
  · by_cases h : a r = 0
    · exact e'.support (by simpa [h] using ne)
    · exact e.support h
  · simpa only [Pi.add_apply, add_mul] using (e.hasSum z).add (e'.hasSum z)

theorem smul (e : Expansion N f a) (c : ℂ) : Expansion N (c • f) (c • a) :=
  ⟨e.pos, fun ne => e.support (fun h => ne (by simp [h])), fun z => by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (e.hasSum z).mul_left c⟩

end Expansion

namespace Width

theorem zero (h : 0 < N) : Width N 0 := ⟨h, _, HasQ.zero _⟩

theorem add (h : Width N f) (h' : Width N g) : Width N (f+g) :=
  ⟨h.pos, _, h.exists_hasQ.choose_spec.add h'.exists_hasQ.choose_spec⟩

theorem smul (h : Width N f) (c : ℂ) : Width N (c • f) :=
  ⟨h.pos, _, h.exists_hasQ.choose_spec.smul c⟩

end Width

namespace Regular

theorem common (h : Regular f) (h' : Regular g) : ∃ N, Width N f ∧ Width N g := by
  obtain ⟨N,h⟩ := h
  obtain ⟨M,h'⟩ := h'
  have hp := mul_pos h.pos h'.pos
  exact ⟨_, h.widen (dvd_mul_right ..) hp, h'.widen (dvd_mul_left ..) hp⟩

theorem zero : Regular 0 := (Width.zero (Nat.zero_lt_one)).regular
theorem add (h : Regular f) (h' : Regular g) : Regular (f+g) := by
  obtain ⟨_,h,h'⟩ := h.common h'
  exact (h.add h').regular
theorem smul (h : Regular f) (c : ℂ) : Regular (c • f) := (h.choose_spec.smul c).regular

end Regular

private theorem exists_Q :
    ∃ L : (ℍ → ℂ) →ₗ[ℂ] (ℚ → ℂ), ∀ {f N a}, Expansion N f a → L f = a := by
  let S : Submodule ℂ (ℍ → ℂ) := ⟨⟨⟨{f | Regular f}, Regular.add⟩, Regular.zero⟩,
    fun c _ h => Regular.smul h c⟩
  choose n c h using show ∀ f : S, ∃ N a, Expansion N f.val a from fun f => by
    obtain ⟨N,h⟩ := f.property
    exact ⟨_, h.exists_expansion⟩
  let l : S →ₗ[ℂ] (ℚ → ℂ) :=
    { toFun := c
      map_add' := fun f g =>
        let hp := mul_pos (h f).pos (h g).pos
        (h _).unique (((h f).widen (dvd_mul_right ..) hp).add
          ((h g).widen (dvd_mul_left ..) hp))
      map_smul' := fun d f => (h _).unique ((h f).smul d) }
  obtain ⟨L,e⟩ := l.exists_extend
  exact ⟨L, fun {f _ _} hf =>
    let v : S := ⟨f, hf.width.regular⟩
    (LinearMap.congr_fun e v).trans ((h v).unique hf)⟩

/-- Coefficient of `q^r`. -/
@[no_expose] def Q (r : ℚ) : (ℍ → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj r ∘ₗ exists_Q.choose

theorem Expansion.Q_eq (e : Expansion N f a) (r : ℚ) : Q r f = a r :=
  congrFun (exists_Q.choose_spec e) r

namespace Width

theorem expansion (h : Width N f) : Expansion N f (fun r => Q r f) := by
  obtain ⟨a,e⟩ := h.exists_expansion
  rwa [funext e.Q_eq]

theorem support (h : Width N f) (ne : Q r f ≠ 0) : ∃ n : ℕ, r = n / N :=
  h.expansion.support ne

theorem hasQ (h : Width N f) : HasQ N f (fun n => Q (n / N) f) :=
  h.expansion.hasQ

end Width

theorem Q_eq_of_hasQ (h : HasQ N f c) (hN : 0 < N) (n : ℕ) :
    Q (n / N) f = c n :=
  (Width.hasQ ⟨hN,_,h⟩).unique h (Nat.cast_pos.mpr hN) n

namespace Regular

theorem hasSum (h : Regular f) (z : ℍ) :
    HasSum (fun r : ℚ => Q r f * Complex.exp (2 * Real.pi * Complex.I * r * z)) (f z) :=
  h.choose_spec.expansion.hasSum z

theorem ext (h : Regular f) (h' : Regular g) (e : ∀ r, Q r f = Q r g) : f = g :=
  funext fun z => (h.hasSum z).unique (by simp_rw [e]; exact h'.hasSum z)

theorem nonneg (h : Regular f) (ne : Q r f ≠ 0) : 0 ≤ r := by
  obtain ⟨_,rfl⟩ := h.choose_spec.support ne
  positivity

theorem Q_neg (h : Regular f) (neg : r < 0) : Q r f = 0 :=
  not_ne_iff.mp (not_le.mpr neg ∘ h.nonneg)

theorem finite_support (h : Regular f) (r : ℚ) :
    {t | t ≤ r ∧ Q t f ≠ 0}.Finite := by
  obtain ⟨N,h⟩ := h
  obtain ⟨m,hm⟩ := exists_nat_gt (r * N)
  refine ((Set.finite_Iio m).image (fun n : ℕ => (n:ℚ)/N)).subset ?_
  rintro t ⟨le,ne⟩
  obtain ⟨n,rfl⟩ := h.support ne
  exact ⟨n, Nat.cast_lt.mp (((div_le_iff₀ (Nat.cast_pos.mpr h.pos)).mp le).trans_lt hm), rfl⟩

end Regular

open CongruenceSubgroup

variable {k : ℤ}

theorem width_gamma [NeZero N] (f : CuspForm Γ(N) k) : Width N f :=
  ⟨NeZero.pos _, _, hasQ_gamma f⟩

theorem Q_gamma [NeZero N] (f : CuspForm Γ(N) k) (n : ℕ) :
    Q (n/N) f = (qExpansion N f).coeff n := Q_eq_of_hasQ (hasQ_gamma f) (NeZero.pos _) n

theorem width_gamma1 (f : CuspForm (Gamma1 N) k) : Width 1 f :=
  ⟨one_pos, coeff f, by simpa using hasQ f⟩

theorem Q_gamma1 (f : CuspForm (Gamma1 N) k) (n : ℕ) :
    Q n f = coeff f n := by
  simpa using Q_eq_of_hasQ (N := 1) (f := f) (c := coeff f) (by simpa using hasQ f) one_pos n

theorem regular_global (h : Global k f) : Regular f := by
  obtain ⟨N,hN,hN'⟩ := h.inv
  exact (width_gamma (h.bundle hN')).regular

theorem Q_zero_global (h : Global k f) : Q 0 f = 0 := by
  obtain ⟨N,hN,hN'⟩ := h.inv
  have e := Q_gamma (h.bundle hN') 0
  rw [CuspFormClass.qExpansion_coeff_zero _ (Nat.cast_pos.mpr (NeZero.pos _))
    (mem_strictPeriods_gamma N), Nat.cast_zero, zero_div] at e
  exact e

/-! ### Product -/

theorem expansion_const (hN : 0 < N) (x : ℂ) :
    Expansion N (fun _ => x) (fun r => if r = 0 then x else 0) := by
  refine ⟨hN, ?_, fun z => ?_⟩
  · rintro r h
    split at h
    · subst r
      exact ⟨0, by simp⟩
    · exact (h rfl).elim
  · convert hasSum_single (0 : ℚ) (f := fun r : ℚ => (if r = 0 then x else 0) *
      Complex.exp (2 * Real.pi * Complex.I * r * z)) (fun r hr => by simp [hr]) using 1
    simp

theorem Q_const (r : ℚ) (x : ℂ) : Q r (fun _ => x) = if r = 0 then x else 0 :=
  (expansion_const (N := 1) one_pos x).Q_eq _

theorem hasQ_mul {w : ℝ} (h : HasQ w f c) (h' : HasQ w g d) :
    HasQ w (f*g) (fun n => ∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) := by
  intro z
  have sf := (h z).summable.norm
  have sg := (h' z).summable.norm
  rw [Pi.mul_apply, ← (h z).tsum_eq, ← (h' z).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sf sg]
  convert! (summable_norm_sum_mul_antidiagonal_of_summable_norm sf sg).of_norm.hasSum using 1
  funext n
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

namespace Width

theorem const (h : 0 < N) (x : ℂ) : Width N (fun _ => x) := (expansion_const h x).width

theorem mul (h : Width N f) (h' : Width N g) : Width N (f*g) :=
  ⟨h.pos, _, hasQ_mul h.hasQ h'.hasQ⟩

theorem Q_mul (h : Width N f) (h' : Width N g) (n : ℕ) :
    Q (n/N) (f*g) = ∑ p ∈ Finset.antidiagonal n, Q (p.1/N) f * Q (p.2/N) g :=
  Q_eq_of_hasQ (hasQ_mul h.hasQ h'.hasQ) h.pos _

end Width

namespace Regular

theorem const (x : ℂ) : Regular (fun _ => x) :=
  (Width.const (N := 1) one_pos x).regular

theorem mul (h : Regular f) (h' : Regular g) : Regular (f*g) := by
  obtain ⟨_,h,h'⟩ := h.common h'
  exact (h.mul h').regular

theorem Q_mul' (h : Regular f) (h' : Regular g) (r : ℚ)
    (s : Finset ℚ) (hs : ∀ t, Q t f ≠ 0 → Q (r-t) g ≠ 0 → t ∈ s) :
    Q r (f*g) = ∑ t ∈ s, Q t f * Q (r-t) g := by
  obtain ⟨N,h,h'⟩ := h.common h'
  let i (n : ℕ) := (n:ℚ)/N
  have inj : Function.Injective i := Expansion.inj h.pos
  have add (a b : ℕ) : i (a+b) = i a + i b := by simp [i,add_div]
  have both (t) (ht : Q t f * Q (r-t) g ≠ 0) :
      ∃ a b, t = i a ∧ r - t = i b ∧ r = i (a+b) := by
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ht
    obtain ⟨a,rfl⟩ := h.support ha
    obtain ⟨b,e⟩ := h'.support hb
    exact ⟨a,b,rfl,e, by rw [add]; exact sub_eq_iff_eq_add'.mp e⟩
  by_cases hr : ∃ n, r = i n
  · obtain ⟨n,rfl⟩ := hr
    have E (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal n) :
        i n - i p.1 = i p.2 := by rw [← Finset.mem_antidiagonal.mp hp, add, add_sub_cancel_left]
    refine (h.Q_mul h' n).trans (Finset.sum_bij_ne_zero (fun p _ _ => i p.1) ?_ ?_ ?_ ?_)
    · intro p hp ne
      exact hs _ (mul_ne_zero_iff.mp ne).1 (by rw [E p hp]; exact (mul_ne_zero_iff.mp ne).2)
    · intro p hp _ t ht _ e
      exact Prod.ext (inj e) (inj (by rw [← E p hp, e, E t ht]))
    · intro t _ ne
      obtain ⟨a,b,rfl,e,eq⟩ := both t ne
      rw [e] at ne
      exact ⟨(a,b), Finset.mem_antidiagonal.mpr (inj eq).symm, ne, rfl⟩
    · intro p hp _
      rw [E p hp]
  · rw [not_ne_iff.mp (hr ∘ (h.mul h').support)]
    refine (Finset.sum_eq_zero (fun t _ => not_ne_iff.mp fun ne => ?_)).symm
    obtain ⟨_,_,_,_,e⟩ := both t ne
    exact hr ⟨_,e⟩

theorem Q_mul (h : Regular f) (h' : Regular g) (r : ℚ)
    (s : Finset ℚ) (hs : ∀ t ≤ r, Q t f ≠ 0 → t ∈ s) :
    Q r (f*g) = ∑ t ∈ s, Q t f * Q (r-t) g :=
  h.Q_mul' h' r s fun _ ne ne' => hs _ (sub_nonneg.mp (h'.nonneg ne')) ne

theorem Q_mul_finsum (h : Regular f) (h' : Regular g) (r : ℚ) :
    Q r (f*g) = ∑ᶠ t, Q t f * Q (r-t) g := by
  let hs := h.finite_support r
  rw [h.Q_mul h' r hs.toFinset (fun _ le ne => hs.mem_toFinset.mpr ⟨le,ne⟩)]
  refine (finsum_eq_sum_of_support_subset _ ?_).symm
  intro t ht
  obtain ⟨ne,ne'⟩ := mul_ne_zero_iff.mp ht
  exact hs.mem_toFinset.mpr ⟨sub_nonneg.mp (h'.nonneg ne'),ne⟩

end Regular

def regularAlgebra : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | Regular f}
  add_mem' := Regular.add
  mul_mem' := Regular.mul
  algebraMap_mem' x := Regular.const x

/-! ### Affine substitution -/

theorem Width.expansion_affine (h : Width N f) (a : ℚ) (ha : 0 < a) (b : ℂ)
    (φ : ℍ → ℍ) (e : ∀ z : ℍ, (φ z : ℂ) = a*z + b) :
    Expansion (N * a.den) (f ∘ φ)
      (fun r => Q (r/a) f * Complex.exp (2 * Real.pi * Complex.I * ((r/a:ℚ):ℂ) * b)) := by
  refine ⟨mul_pos h.pos a.den_pos, ?_, fun z => ?_⟩
  · intro r ne
    obtain ⟨n,eq⟩ := h.support (mul_ne_zero_iff.mp ne).1
    refine ⟨n*a.num.toNat, ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm, show (a.num.toNat:ℚ) = a.num from
      by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr ha.le)]
    rw [← eq, Rat.num_div_den, div_mul_cancel₀ _ ha.ne']
  · let E : ℚ ≃ ℚ :=
      ⟨(· * a), (· / a), fun _ => mul_div_cancel_right₀ _ ha.ne', fun _ => div_mul_cancel₀ _ ha.ne'⟩
    rw [← E.hasSum_iff]
    convert! h.regular.hasSum (φ z) using 1
    funext t
    simp only [Function.comp_apply, E, Equiv.coe_fn_mk, mul_div_cancel_right₀ _ ha.ne',
      mul_assoc, ← Complex.exp_add, e, Rat.cast_mul]
    ring_nf

namespace Regular

theorem affine (h : Regular f) (a : ℚ) (ha : 0 < a) (b : ℂ)
    (φ : ℍ → ℍ) (e : ∀ z : ℍ, (φ z : ℂ) = a*z + b) : Regular (f ∘ φ) :=
  (h.choose_spec.expansion_affine a ha b φ e).width.regular

theorem Q_affine (h : Regular f) (a : ℚ) (ha : 0 < a) (b : ℂ)
    (φ : ℍ → ℍ) (e : ∀ z : ℍ, (φ z : ℂ) = a*z + b) (r : ℚ) :
    Q r (f ∘ φ) = Q (r/a) f * Complex.exp (2 * Real.pi * Complex.I * ((r/a:ℚ):ℂ) * b) :=
  (h.choose_spec.expansion_affine a ha b φ e).Q_eq _

theorem width (h : Regular f) (hN : 0 < N)
    (hs : ∀ r, Q r f ≠ 0 → ∃ n : ℕ, r = n/N) : Width N f :=
  Expansion.width (a := fun r => Q r f) ⟨hN, hs _, h.hasSum⟩

theorem width_of_period (h : Regular f) (hN : 0 < N)
    (hp : ∀ z w : ℍ, (w : ℂ) = (z:ℂ)+N → f w = f z) : Width N f := by
  refine h.width hN fun r hr => ?_
  let φ (z : ℍ) : ℍ := ⟨(z:ℂ)+N, by simpa using z.im_pos⟩
  have e := h.Q_affine 1 one_pos N φ (fun z => by simp [φ]) r
  rw [show f ∘ φ = f from funext fun z => hp z _ rfl, div_one] at e
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp
    (mul_left_cancel₀ hr (e.symm.trans (mul_one _).symm))
  rw [mul_assoc (2 * _ * _), mul_comm (n:ℂ)] at hn
  have t : r*N = n := by exact_mod_cast mul_left_cancel₀ (by simp [Real.pi_ne_zero]) hn
  lift n to ℕ using by
    have : (0:ℚ) ≤ n := t ▸ mul_nonneg (h.nonneg hr) (Nat.cast_nonneg _)
    exact_mod_cast this
  exact ⟨n, (eq_div_iff (by positivity)).mpr (by simpa using t)⟩

end Regular

end OAI.NumberTheory.Transcendence.Modularity
