module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupClaims
import Mathlib.NumberTheory.MulChar.Lemmas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups MixedTate.Modular.Weight Matrix Arith.Local Filter
open scoped ComplexConjugate


variable {ι : Type} {f g : Form} {N : ℕ}

lemma Form.w_pos (f : Form) : 0 < f.w := Nat.succ_pos _
lemma Form.w_ne (f : Form) : (f.w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr f.w_pos.ne'

lemma tpi_ne : tpi ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

lemma primes_iff {P : ℕ → Prop} :
    (∀ᶠ p : Nat.Primes in cofinite, P p) ↔ ∀ᶠ p : ℕ in atTop, p.Prime → P p := by
  have hi : Function.Injective (fun p : Nat.Primes => p.val) := Subtype.val_injective
  rw [← hi.comap_cofinite_eq, Nat.cofinite_eq_atTop, eventually_comap]
  apply eventually_congr (Eventually.of_forall fun n => ?_)
  exact ⟨fun h hn => h ⟨n,hn⟩ rfl, fun h p e => e.symm ▸ h (e ▸ p.property)⟩

lemma good (N : ℕ) [NeZero N] : ∀ᶠ p : Nat.Primes in cofinite, ¬ p.val ∣ N :=
  primes_iff.mpr ((eventually_gt_atTop N).mono fun _ h _ h' =>
    h.not_ge (Nat.le_of_dvd (NeZero.pos _) h'))

lemma good_char [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∀ᶠ p : Nat.Primes in cofinite, χ p.val ≠ 0 := by
  filter_upwards [good N] with p h
  rwa [MulChar.apply_ne_zero_iff, ZMod.isUnit_iff_coprime, p.property.coprime_iff_not_dvd]

lemma inv_char (χ : DirichletCharacter ℂ N) (x : ZMod N) : χ⁻¹ x = (χ x)⁻¹ := by
  rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv]

lemma conj_char [NeZero N] (χ : DirichletCharacter ℂ N) (x : ZMod N) :
    conj (χ x) = (χ x)⁻¹ := by
  change star _ = _
  rw [MulChar.star_apply', inv_char]

lemma good_changeLevel [NeZero N] {M : ℕ} (χ : DirichletCharacter ℂ M) (h : M ∣ N) :
    ∀ᶠ p : Nat.Primes in cofinite, χ.changeLevel h p.val = χ p.val := by
  filter_upwards [good N] with p hp
  simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ h
    ((p.property.coprime_iff_not_dvd.mpr hp).isCoprime)

lemma char_one (χ : DirichletCharacter ℂ N) (h : N = 1) (x : ZMod N) :
    χ x = 1 := by
  subst N
  rw [Subsingleton.elim x 1, map_one]

lemma Form.eps_one (h : f.level = 1) (x : ZMod f.level) : f.eps x = 1 :=
  char_one _ h x

lemma Form.good_conj [Theory] (f : Form) :
    ∀ᶠ p : Nat.Primes in cofinite, conj (f.a p) = (f.eps p.val)⁻¹ * f.a p := by
  filter_upwards [good f.level] with p hp
  exact Theory.conjugate f.form p.property hp

lemma TwistBy.conj_a [NeZero N] {χ : DirichletCharacter ℂ N} (h : TwistBy f g χ) :
    ∀ᶠ p : Nat.Primes in cofinite, conj (g.a p) = (χ p.val)⁻¹ * conj (f.a p) := by
  unfold TwistBy at h
  filter_upwards [h] with p hp
  rw [hp, map_mul, conj_char]

lemma twistBy_of_conj_a [NeZero N] {χ : DirichletCharacter ℂ N}
    (h : ∀ᶠ p : Nat.Primes in cofinite, conj (g.a p) = (χ p.val)⁻¹ * conj (f.a p)) :
    TwistBy f g χ := by
  unfold TwistBy
  filter_upwards [h] with p hp
  rw [← conj_char, ← map_mul] at hp
  exact (starRingEnd ℂ).injective hp

lemma TwistBy.twist [NeZero N] {χ : DirichletCharacter ℂ N} (h : TwistBy f g χ) :
    Twist f g :=
  ⟨_, inferInstance, χ, h⟩

namespace Twist

lemma refl (f : Form) : Twist f f := by
  refine ⟨1, inferInstance, 1, Eventually.of_forall fun p => ?_⟩
  rw [char_one _ rfl, one_mul]

lemma symm (h : Twist f g) : Twist g f := by
  obtain ⟨N, _, χ, h⟩ := h
  refine ⟨_, inferInstance, χ⁻¹, ?_⟩
  unfold TwistBy at *
  filter_upwards [h, good_char χ] with p hp ne
  rw [inv_char, hp, inv_mul_cancel_left₀ ne]

lemma trans {k : Form} (h : Twist f g) (h' : Twist g k) : Twist f k := by
  obtain ⟨M, _, χ, h⟩ := h
  obtain ⟨N, _, ψ, h'⟩ := h'
  have a : M ∣ M*N := dvd_mul_right ..
  have b : N ∣ M*N := dvd_mul_left ..
  refine ⟨M*N, inferInstance, ψ.changeLevel b * χ.changeLevel a, ?_⟩
  unfold TwistBy at *
  filter_upwards [h, h', good_changeLevel χ a, good_changeLevel ψ b] with p h h' ha hb
  rw [MulChar.mul_apply, ha, hb, h', h, mul_assoc]

lemma equivalence : Equivalence Twist :=
  ⟨refl, symm, trans⟩

lemma forward (h : Twist f g) {K} (h' : CMBy f K) : CMBy g K := by
  obtain ⟨M, _, χ, h⟩ := h
  obtain ⟨N, nz, ψ, ne, h', cut⟩ := h'
  refine ⟨N, nz, ψ, ne, ?_, cut⟩
  unfold TwistBy at *
  filter_upwards [h, h'] with p hp hp'
  rw [hp, mul_left_comm, ← hp']

lemma cmBy_eq (h : Twist f g) : CMBy f = CMBy g :=
  funext fun _ => propext ⟨h.forward, h.symm.forward⟩

lemma cm_iff (h : Twist f g) : CM f ↔ CM g :=
  exists_congr fun _ => ⟨h.forward, h.symm.forward⟩

end Twist

lemma CMBy.cm {K} (h : CMBy f K) : CM f := ⟨_, h⟩

/-! ### Counting -/

def twistClass (f : Form) : Set Form := {g | Twist f g}

lemma twistClass_eq : twistClass f = twistClass g ↔ Twist f g := by
  refine ⟨fun h => ?_, fun h => Set.ext fun _ => ⟨h.symm.trans, h.trans⟩⟩
  show g ∈ twistClass f
  rw [h]
  exact Twist.refl _

lemma classes_congr {F G : ι → Form} (h : ∀ i, Twist (F i) (G i)) : classes F = classes G := by
  refine Set.ext fun _ => exists_congr fun i =>
    and_congr (not_congr (h i).cm_iff) ?_
  change (_ = twistClass (F i)) ↔ _
  rw [twistClass_eq.mpr (h i)]; rfl

lemma fields_congr {F G : ι → Form} (h : ∀ i, Twist (F i) (G i)) : fields F = fields G :=
  Set.ext fun _ => exists_congr fun i => ⟨(h i).forward, (h i).symm.forward⟩

lemma finite_classes [Finite ι] (F : ι → Form) : (classes F).Finite :=
  (Set.finite_range fun i => twistClass (F i)).subset (by rintro _ ⟨i, _, rfl⟩; exact ⟨_, rfl⟩)

lemma finite_fields [Finite ι] {F : ι → Form}
    (h : ∀ i, {K | CMBy (F i) K}.Subsingleton) : (fields F).Finite :=
  (Set.finite_iUnion fun i => (h i).finite).subset (by intro x hx; rwa [Set.mem_iUnion])

lemma counts_free {F : ι → Form} (h : ∀ i, ¬ CM (F i))
    (hi : ∀ i j, Twist (F i) (F j) → i = j) :
    Nat.card (classes F) = Nat.card ι ∧ Nat.card (fields F) = 0 := by
  constructor
  · symm
    let e (i : ι) : classes F := ⟨twistClass (F i), i, h i, rfl⟩
    refine Nat.card_congr (Equiv.ofBijective e ⟨fun i j eq => ?_, ?_⟩)
    · exact hi i j (twistClass_eq.mp (congrArg Subtype.val eq))
    · rintro ⟨_, i, _, rfl⟩; exact ⟨i, rfl⟩
  · refine Nat.card_eq_zero.mpr (Or.inl ⟨?_⟩)
    rintro ⟨_, i, hK⟩; exact h i hK.cm

/-! ### Indexing and level one -/

def Form.bar (f : Form) : Form := ⟨_, f.form.bar⟩

section
variable [Theory] {geo : GeoPred} {P : GL (Fin 2) ℂ}

lemma Form.bar_a (f : Form) (n : ℕ) : f.bar.a n = conj (f.a n) :=
  f.form.bar_a _

lemma Form.twist_bar (f : Form) : Twist f f.bar := by
  refine ⟨_, inferInstance, f.eps⁻¹, ?_⟩
  unfold TwistBy
  filter_upwards [f.good_conj] with p hp
  rw [bar_a, hp, inv_char]

lemma indexed_false : IndexedPeriod geo false f P ↔ IndexedPeriod geo true f.bar P := by
  simp only [IndexedPeriod, Form.bar_a, starRingEnd_self_apply, ↓reduceIte,
    Bool.false_eq_true]

lemma matched_period (h : HasPeriod geo f P) :
    ∃ g, Twist f g ∧ f.w = g.w ∧ IndexedPeriod geo true g P := by
  rcases h with ⟨_|_, h⟩
  · exact ⟨_, f.twist_bar, rfl, indexed_false.mp h⟩
  · exact ⟨_, Twist.refl _, rfl, h⟩

end

lemma level_one_exclusion (h : LevelOneTwist) (hf : f.level = 1) (hg : g.level = 1)
    [NeZero N] {χ : DirichletCharacter ℂ N} (ht : TwistBy f g χ)
    (h' : f.n = g.n ∧
      ∀ᶠ p : Nat.Primes in cofinite, g.eps p.val = χ p.val ^ 2 * f.eps p.val) :
    f = g ∧ χ = 1 := by
  obtain ⟨e,he⟩ := h'
  simp only [Form.eps_one hf, Form.eps_one hg, mul_one] at he
  rcases f with ⟨n,f⟩; rcases g with ⟨m,g⟩; change n = m at e; subst m
  obtain ⟨rfl,hχ⟩ := h f g hf hg χ (primes_iff.mp <| by
    unfold TwistBy at ht
    filter_upwards [ht, he] with p hp hp'
    exact ⟨hp, hp'.symm⟩)
  exact ⟨rfl,hχ⟩

/-! ### Only determinants

We use a local chart argument in the coordinate ring modulo determinant
relations. We need no primary decomposition, reducedness or dimension theory.
-/

open MvPolynomial

namespace DetChart

open IntermediateField Cardinal

variable {K E A : Type} [Field K] [Field E] [CommRing A] [Algebra K E] [Algebra K A]

lemma independent [Finite ι] (x : ι → E)
    (h : mk ι ≤ Algebra.trdeg K (adjoin K (Set.range x))) :
    AlgebraicIndependent K x := by
  let L := adjoin K (Set.range x)
  let y (i : ι) : L := ⟨x i, subset_adjoin K _ (Set.mem_range_self i)⟩
  let T := adjoin K (Set.range y)
  have top : T = ⊤ := by
    have sub : L ≤ T.map L.val := by
      refine adjoin_le_iff.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact ⟨y i, subset_adjoin K _ (Set.mem_range_self i), rfl⟩
    apply top_unique; intro z _
    obtain ⟨w,hw,e⟩ := sub z.property
    exact (show w = z from Subtype.ext e) ▸ hw
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) L := by
    apply isAlgebraic_adjoin_iff_top.mp
    unfold T at top; rw [top]
    exact ⟨fun z => isAlgebraic_algebraMap (A := L)
      (⟨z,trivial⟩ : (⊤ : IntermediateField K L))⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite
    K y h).1.map' (f := L.val) L.val.injective

def frac (B : Subalgebra K A) (S : Submonoid A) : Subalgebra K A where
  carrier := {a | ∃ d ∈ B, d ∈ S ∧ d * a ∈ B}
  add_mem' := by
    rintro a b ⟨d,hd,sd,ad⟩ ⟨e,he,se,be⟩
    refine ⟨_,B.mul_mem hd he,S.mul_mem sd se,?_⟩
    rw [mul_add, mul_assoc d e b, mul_comm d, mul_assoc]
    exact B.add_mem (B.mul_mem he ad) (B.mul_mem hd be)
  mul_mem' := by
    rintro a b ⟨d,hd,sd,ad⟩ ⟨e,he,se,be⟩
    refine ⟨_,B.mul_mem hd he,S.mul_mem sd se,?_⟩
    rw [mul_mul_mul_comm]
    exact B.mul_mem ad be
  algebraMap_mem' x := ⟨1,B.one_mem,S.one_mem,by rw [one_mul]; exact B.algebraMap_mem _⟩

lemma le_frac (B : Subalgebra K A) (S : Submonoid A) : B ≤ frac B S :=
  fun _ h => ⟨1, B.one_mem, S.one_mem, by rw [one_mul]; exact h⟩

lemma injective (φ : A →ₐ[K] E) [Finite ι]
    (count : mk ι ≤ Algebra.trdeg K (adjoin K (Set.range φ)))
    (charts : ∀ (m m' : Ideal A) [m.IsPrime] [m'.IsPrime], ∃ x : ι → A,
      ⊤ ≤ frac (Algebra.adjoin K (Set.range x)) (m.primeCompl ⊓ m'.primeCompl)) :
    Function.Injective φ := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  by_contra h
  let I : Ideal A := LinearMap.ker (LinearMap.mulRight A a)
  have : I ≠ ⊤ := by
    intro e
    have : 1 * a = 0 := show 1 ∈ I by rw [e]; trivial
    exact h (by simpa only [one_mul] using this)
  obtain ⟨m,hm,le⟩ := I.exists_le_maximal this
  have := RingHom.ker_isPrime φ
  obtain ⟨x,hx⟩ := charts m (RingHom.ker φ)
  let B := Algebra.adjoin K (Set.range x)
  let L := adjoin K (Set.range (φ ∘ x))
  have sub : B ≤ L.toSubalgebra.comap φ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i,rfl⟩
    exact subset_adjoin K _ (Set.mem_range_self i)
  have sub' : adjoin K (Set.range φ) ≤ L := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨d,hd,⟨_,ne⟩,hz⟩ := hx (show z ∈ (⊤ : Subalgebra K A) from trivial)
    rw [← inv_mul_cancel_left₀ (show φ d ≠ 0 from ne) (φ z), ← map_mul]
    exact L.mul_mem (L.inv_mem (sub hd)) (sub hz)
  have ai := independent (φ ∘ x)
    (count.trans (trdeg_le_of_injective _ (inclusion sub').injective))
  obtain ⟨d,_,⟨ne,_⟩,hz⟩ := hx (show a ∈ (⊤ : Subalgebra K A) from trivial)
  apply ne
  apply le
  change d * a = 0
  rw [← aeval_range] at hz
  obtain ⟨p,hp⟩ := hz
  change aeval x p = _ at hp
  have : p = 0 := by
    apply ai
    rw [map_zero, Function.comp_def, ← comp_aeval_apply, hp, map_mul, ha, mul_zero]
  rw [← hp, this, map_zero]

lemma pivot (m : Ideal A) [hm : m.IsPrime] (u v y z : A) (h : IsUnit (u*y - v*z)) :
    ∀ᶠ r : K in cofinite, u + algebraMap K A r * v ∈ m.primeCompl := by
  simp_rw [Ideal.mem_primeCompl_iff]
  refine eventually_cofinite.mpr (Set.Subsingleton.finite ?_)
  intro r hr s hs
  have hr := not_not.mp hr
  have hs := not_not.mp hs
  by_contra hne
  have h1 : algebraMap K A (r-s) ∉ m :=
    fun he => hm.ne_top (m.eq_top_of_isUnit_mem he ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map _))
  have h2 : v ∈ m := by
    refine (hm.mem_or_mem (x := algebraMap K A (r-s)) ?_).resolve_left h1
    rw [map_sub, sub_mul, ← add_sub_add_left_eq_sub _ _ u]
    exact m.sub_mem hr hs
  have h3 := (m.add_mem_iff_left (m.mul_mem_left _ h2)).mp hr
  exact hm.ne_top (m.eq_top_of_isUnit_mem
    (m.sub_mem (m.mul_mem_right y h3) (m.mul_mem_right z h2)) h)

abbrev Index (ι : Type) := Option (ι × Fin 3)

lemma charts [Infinite K] (X : Vars ι → A) (c : ι → Kˣ) (w : ι → ℕ)
    (gen : ⊤ ≤ Algebra.adjoin K (Set.range X))
    (eqn : ∀ i, X none ^ w i * (X (some (i,0,0)) * X (some (i,1,1)) -
      X (some (i,0,1)) * X (some (i,1,0))) = algebraMap K A (c i).val)
    (m m' : Ideal A) [hm : m.IsPrime] [hm' : m'.IsPrime] :
    ∃ x : Index ι → A,
    ⊤ ≤ frac (Algebra.adjoin K (Set.range x)) (m.primeCompl ⊓ m'.primeCompl) := by
  let t i := X none ^ w i
  let u i := X (some (i,0,0))
  let v i := X (some (i,0,1))
  let z i := X (some (i,1,0))
  let y i := X (some (i,1,1))
  let S := m.primeCompl ⊓ m'.primeCompl
  have unit (i) : IsUnit (t i) ∧ IsUnit (u i * y i - v i * z i) :=
    IsUnit.mul_iff.mp (by unfold t u y v z; rw [eqn]; exact (c i).isUnit.map _)
  have choice (i) : ∃ r : K, u i + algebraMap K A r * v i ∈ S :=
    ((pivot m _ _ _ _ (unit i).2).and (pivot m' _ _ _ _ (unit i).2)).exists
  choose r hr using choice
  let s i := algebraMap K A (r i)
  let b i := z i + s i * y i
  let x : Index ι → A
    | none => X none
    | some (i,j) => ![u i, v i, b i] j
  let B := Algebra.adjoin K (Set.range x)
  have h (j) : x j ∈ B := Algebra.subset_adjoin (Set.mem_range_self _)
  refine ⟨x, gen.trans (Algebra.adjoin_le ?_)⟩
  rintro _ ⟨_|⟨i,j,k⟩,rfl⟩
  · exact le_frac B S (h none)
  have th : t i ∈ B := B.pow_mem (h none) _
  have ts : t i ∈ S := ⟨fun he => hm.ne_top (m.eq_top_of_isUnit_mem he (unit i).1),
    fun he => hm'.ne_top (m'.eq_top_of_isUnit_mem he (unit i).1)⟩
  have uh : u i ∈ B := h (some (i,0))
  have vh : v i ∈ B := h (some (i,1))
  have bh : b i ∈ B := h (some (i,2))
  have sh : s i ∈ B := B.algebraMap_mem _
  have yh : y i ∈ frac B S := by
    refine ⟨t i * (u i + s i * v i),
      B.mul_mem th (B.add_mem uh (B.mul_mem sh vh)), S.mul_mem ts (hr i), ?_⟩
    rw [show _ * y i = algebraMap K A (c i).val + t i * v i * b i by
      rw [← eqn]; unfold b t u y v z; ring]
    exact B.add_mem (B.algebraMap_mem _) (B.mul_mem (B.mul_mem th vh) bh)
  fin_cases j <;> fin_cases k
  · exact le_frac B S uh
  · exact le_frac B S vh
  · show z i ∈ frac B S
    rw [show z i = b i - s i * y i from (add_sub_cancel_right ..).symm]
    exact sub_mem (le_frac B S bh) (mul_mem (le_frac B S sh) yh)
  · exact yh

end DetChart

open Cardinal

lemma onlyDet [Finite ι] (F : ι → Form) (P : ι → GL (Fin 2) ℂ)
    (det : ∀ i, tpi ^ (F i).w * (P i).val.det ∈ qbar)
    (deg : degree P = 3 * Nat.card ι + 1) : OnlyDet F P := by
  have := Fintype.ofFinite ι
  let c (i) : qbarˣ := Units.mk0 ⟨_, det i⟩ (by
    intro e
    exact mul_ne_zero (pow_ne_zero _ tpi_ne) ((P i).det.ne_zero)
      (congrArg Subtype.val e))
  let I := Ideal.span (Set.range (detRelation F c))
  let q := Ideal.Quotient.mkₐ qbar I
  let x j := q (X j)
  have ker : I ≤ RingHom.ker (aeval (tuple P)) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [detRelation, det_fin_two, of_apply, map_sub, map_mul, map_pow, aeval_X,
      aeval_C, tuple, sub_eq_zero]
    rw [← det_fin_two]
    rfl
  let φ := Ideal.Quotient.liftₐ I (aeval (tuple P)) (fun _ h => ker h)
  have count : mk (DetChart.Index ι) = degree P := by
    rw [deg, DetChart.Index, mk_option, mk_prod, lift_id, lift_id, mk_fin, mk_fintype,
      Nat.card_eq_fintype_card, Nat.cast_ofNat, mul_comm]
  have inj : Function.Injective φ := by
    refine DetChart.injective (ι := DetChart.Index ι) φ ?_
      (DetChart.charts x c (fun i => (F i).w) ?_ ?_)
    · rw [count]
      have sub : Set.range (tuple P) ⊆ Set.range φ := by
        rintro _ ⟨i,rfl⟩
        exact ⟨x i, aeval_X _ _⟩
      exact trdeg_le_of_injective _ (IntermediateField.inclusion
        (IntermediateField.adjoin.mono qbar _ _ sub)).injective
    · have e : aeval x = q := by ext; rw [aeval_X]
      exact le_of_eq ((aeval_range (R:=qbar) x).symm.trans
        ((aeval x).range_eq_top.mpr (e.symm ▸ Ideal.Quotient.mkₐ_surjective _ _))).symm
    · intro i
      have h : q (detRelation F c i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
      rw [detRelation, map_sub, sub_eq_zero, map_mul, map_pow, det_fin_two, map_sub,
        map_mul, map_mul] at h
      exact h.trans (q.commutes _)
  refine ⟨c, fun Q => ⟨fun e => ?_, fun h => ker h⟩⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mp (show q Q = 0 by apply inj; rw [map_zero]; exact e)

/-! ### Reduction

It suffices to work in one indexing convention, and to work one family at a
time including for CM and twist assertions. -/

structure Analysis (F : ι → Form) (P : ι → GL (Fin 2) ℂ) : Prop where
  trdeg : degree P = 1 + 3 * Nat.card (classes F) + Nat.card (fields F)
  det (i : ι) : tpi ^ (F i).w * (P i).val.det ∈ qbar
  twists (i j : ι) {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    TwistBy (F i) (F j) χ → (F i).n = (F j).n ∧
      ∀ᶠ p : Nat.Primes in cofinite, (F j).eps p.val = χ p.val ^ 2 * (F i).eps p.val
  self_twist (i : ι) {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    TwistBy (F i) (F i) χ → χ ≠ 1 → χ ^ 2 = 1 ∧ ∃ K, CutsOut χ K
  imaginary (i : ι) {K} : CMBy (F i) K → Imaginary K
  unique (i : ι) : {K | CMBy (F i) K}.Subsingleton

structure Analyzed (geo : GeoPred) : Prop where
  exists_true (f : Form) : ∃ P, IndexedPeriod geo true f P
  analysis {ι : Type} [Finite ι] (F : ι → Form) (P : ι → GL (Fin 2) ℂ) :
    (∀ i, IndexedPeriod geo true (F i) (P i)) → Analysis F P

namespace Analyzed

variable {geo : GeoPred} (h : Analyzed geo)
include h

lemma some [Finite ι] (F : ι → Form) : ∃ P, Analysis F P := by
  choose P hP using fun i => h.exists_true (F i)
  exact ⟨_, h.analysis F P hP⟩

lemma unique (f : Form) : {K | CMBy f K}.Subsingleton :=
  (h.some (fun _ : Unit => f)).choose_spec.unique ()

lemma twists (f g : Form) [NeZero N] (χ : DirichletCharacter ℂ N) :
    TwistBy f g χ → f.n = g.n ∧
      ∀ᶠ p : Nat.Primes in cofinite, g.eps p.val = χ p.val ^ 2 * f.eps p.val :=
  (h.some ![f,g]).choose_spec.twists 0 1 χ

lemma not_cm (one : LevelOneTwist) (hf : f.level = 1) : ¬ CM f := by
  rintro ⟨_,_,_,χ,ne,hχ,_⟩
  exact ne (level_one_exclusion one hf hf hχ (h.twists _ _ _ hχ)).2

lemma eq_of_twist (one : LevelOneTwist) (hf : f.level = 1) (hg : g.level = 1)
    (ht : Twist f g) : f = g := by
  obtain ⟨_,_,χ,hχ⟩ := ht
  exact (level_one_exclusion one hf hg hχ (h.twists _ _ _ hχ)).1

variable [Theory]

lemma determinant (f : Form) (P : GL (Fin 2) ℂ) (hp : HasPeriod geo f P) :
    tpi ^ f.w * P.val.det ∈ qbar := by
  obtain ⟨g,_,e,hg⟩ := matched_period hp
  rw [e]
  exact (h.analysis (fun _ : Unit => g) (fun _ => P) (fun _ => hg)).det ()

lemma trdeg [Finite ι] (F : ι → Form) (P : ι → GL (Fin 2) ℂ)
    (hp : ∀ i, HasPeriod geo (F i) (P i)) :
    degree P = 1 + 3 * Nat.card (classes F) + Nat.card (fields F) := by
  choose G ht _ he using fun i => matched_period (hp i)
  rw [classes_congr ht, fields_congr ht]
  exact (h.analysis G P he).trdeg

lemma claims (one : LevelOneTwist) : Claims geo where
  exists_period f
    | true => h.exists_true f
    | false => by simp_rw [indexed_false]; exact h.exists_true _
  determinant := h.determinant
  trdeg := h.trdeg
  level_one F P hinj hL hp := by
    obtain ⟨e₁,e₂⟩ := counts_free (fun i => h.not_cm one (hL i))
      (fun i j ht => hinj (h.eq_of_twist one (hL i) (hL j) ht))
    have d := h.trdeg F P hp
    rw [e₁,e₂,Nat.cast_zero,add_zero,add_comm] at d
    exact ⟨d, onlyDet F P (fun i => h.determinant _ _ (hp i)) d⟩
  counting F := ⟨finite_classes F, finite_fields (fun _ => h.unique _)⟩
  twist := Twist.equivalence
  twist_invariant _ _ := Twist.cmBy_eq
  twist_compatible _ _ _ _ _ := h.twists _ _ _
  self_twist f _ _ χ hχ ne := by
    obtain ⟨e,K,hK⟩ := (h.some (fun _ : Unit => f)).choose_spec.self_twist () χ hχ ne
    exact ⟨e,K,hK,_,inferInstance,χ,ne,hχ,hK⟩
  imaginary f _ := (h.some (fun _ : Unit => f)).choose_spec.imaginary ()
  cm_unique f hcm := by
    obtain ⟨_,hK⟩ := hcm
    exact ⟨_, hK, fun _ hL => h.unique f hL hK⟩
  level_one_noncm _ := h.not_cm one
  level_one_twist _ _ := h.eq_of_twist one

end Analyzed

end OAI.NumberTheory.Transcendence.MumfordTate.CForms
