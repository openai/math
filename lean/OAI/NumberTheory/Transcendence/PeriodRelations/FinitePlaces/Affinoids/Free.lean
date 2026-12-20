module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids.Spaces
public import OAI.NumberTheory.Transcendence.TateAlgebra.MaximalIdeals
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids.PowerBounded
import OAI.NumberTheory.Transcendence.TateAlgebra.Smooth


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids

open TateAlgebra
open TateAlgebra.Flavor

variable {K ι κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K] [Finite ι] [Finite κ]
  {A : Type} [CommRing A] [Algebra K A] {s : Flavor}

namespace Free

lemma bounded_norm (I : Ideal (s.Ball ι K)) (y : s.Ball ι K ⧸ I)
    (hy : ∀ x : _ →ₐ[K] K, ‖x y‖ ≤ 1) :
    ∃ C, ∀ n : ℕ, ‖y^n‖ ≤ C := by
  obtain ⟨g, _, iso, _⟩ := completion I
  obtain ⟨C, hC⟩ := Integral.bounded_powers (ι := ι)
    (Ideal.Quotient.mkₐ K (I.map rigidIncl)) (Ideal.Quotient.mkₐ_surjective K (I.map rigidIncl))
    (g y) (fun x => hy (x.comp g))
  refine ⟨C, fun n => ?_⟩
  obtain ⟨a, e, b⟩ := hC n
  rw [← iso.norm_map_of_map_zero (map_zero _), map_pow]
  erw [← e]
  exact (Ideal.Quotient.norm_mk_le _ _).trans b

lemma free_quotient (I : Ideal (s.Ball κ K)) (y : ι → s.Ball κ K ⧸ I)
    (hy : ∀ i (x : _ →ₐ[K] K), ‖x (y i)‖ ≤ 1) :
    ∃ p : s.Ball ι K →ₐ[K] s.Ball κ K ⧸ I, ∀ i, p (s.X i) = y i := by
  have := quotient_ultra I
  choose C hC using fun i => bounded_norm I _ (hy i)
  refine eval_power y C hC (Ideal.Quotient.mkₐ K I) ?_ (fun a => ?_) ?_
  · exact continuous_of_linear_of_bound (map_add _) (𝕜 := ℤ) (map_zsmul _) (C := 1)
      (fun _ => (Ideal.Quotient.norm_mk_le I _).trans (by simp))
  · obtain ⟨g, e, b⟩ := Ideal.Quotient.norm_mk_lt a zero_lt_one
    exact ⟨g, e, b.le⟩
  · rintro rfl
    infer_instance

public theorem free (h : Aff s K A) (y : ι → A)
    (hy : ∀ i (x : A →ₐ[K] K), ‖x (y i)‖ ≤ 1) :
    ∃ p : s.Ball ι K →ₐ[K] A, ∀ i, p (s.X i) = y i := by
  obtain ⟨_, _, q, hq⟩ := h
  let e := Ideal.quotientKerAlgEquivOfSurjective hq
  obtain ⟨p, hp⟩ := free_quotient (RingHom.ker q) (fun i => e.symm (y i))
    (fun i x => hy i (x.comp e.symm.toAlgHom))
  exact ⟨e.toAlgHom.comp p,
    fun i => (congrArg e (hp i)).trans (e.apply_symm_apply _)⟩

omit [IsAlgClosed K] in
lemma shift : ∃ u : s.Ball ι K →ₐ[K] s.Ball (Option ι) K,
    (∀ i, u (s.X i) = s.X (some i)) ∧
    ∀ (d : ℕ) (f g : s.Ball (Option ι) K), ‖f - s.X none ^ d‖ < 1 →
      ∃ q, ∃ b : ℕ → s.Ball ι K,
        g = f*q + ∑ i ∈ Finset.range d, s.X none ^ i * u (b i) := by
  cases s with
  | rigid =>
    refine ⟨T.rename some, T.rename_X _, fun d f g h => T.divide ?_ g⟩
    rwa [show ((1 : Radius) : ℝ) = 1 from rfl, one_pow]
  | dagger =>
    refine ⟨W.rename some, W.rename_X _, fun d f g h => W.Dominant.divide ?_ g⟩
    change W _ K at f
    obtain ⟨c, hc, c1⟩ := exists_between h
    filter_upwards [W.eventually_norm (f - W.X none ^ d) hc] with r h
    obtain ⟨hr, p, hp, b⟩ := h
    refine ⟨hr, p + T.X none ^ d, ?_, ?_⟩
    · rw [map_add, hp, map_pow, W.toW_X]
      exact sub_add_cancel ..
    · rw [add_sub_cancel_right]
      exact (b.trans_lt c1).trans_le (one_le_pow₀ (show 1 ≤ (r : ℝ) from hr.le))

open Filter Topology

omit [CompleteSpace K] [IsAlgClosed K] [Finite ι] [Finite κ] in
lemma small_coeff (f : s.Ball ι K →ₐ[K] A) (fin : f.Finite)
    (u : s.Ball ι K →ₐ[K] s.Ball κ K) (a : A) :
    ∃ c : K, c ≠ 0 ∧ ∃ (d : ℕ) (b : ℕ → s.Ball ι K),
      (∀ i < d, ‖b i‖ < 1 ∧ ‖u (b i)‖ < 1) ∧
      (c • a)^d = ∑ i ∈ Finset.range d, f (b i) * (c • a)^i := by
  let := f.toRingHom.toAlgebra
  have : Module.Finite (s.Ball ι K) A := fin
  obtain ⟨p, mp, e⟩ := Algebra.IsIntegral.isIntegral (R := s.Ball ι K) a
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
    mp.coeff_natDegree, map_one, one_mul] at e
  let d := p.natDegree
  let bp i := -(p.coeff i)
  have m : a^d = ∑ i ∈ Finset.range d, f (bp i) * a^i := by
    simp only [bp, map_neg, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e)
  let b (c : K) i := c ^ (d-i) • bp i
  have one (i : Fin d) : ∀ᶠ c in 𝓝[≠] (0 : K), ‖b c i‖ < 1 ∧ ‖u (b c i)‖ < 1 := by
    simp only [b, map_smul]
    refine (IsOpen.mem_nhds ((isOpen_lt ?_ continuous_const).inter
      (isOpen_lt ?_ continuous_const)) ?_ : {c : K | ‖c ^ (d-i.val) • bp i‖ < 1} ∩
      {c | ‖c ^ (d-i.val) • u (bp i)‖ < 1} ∈ 𝓝 (0 : K)) |> mem_nhdsWithin_of_mem_nhds
    · fun_prop
    · fun_prop
    · simp [zero_pow (show d-i.val ≠ 0 by omega)]
  obtain ⟨c, hc, sm⟩ := ((show ∀ᶠ c in 𝓝[≠] (0 : K), c ≠ 0 from self_mem_nhdsWithin).and (eventually_all.mpr one)).exists
  refine ⟨c, hc, d, b c, fun i hi => sm ⟨i, hi⟩, ?_⟩
  rw [smul_pow, m, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul_pow, map_smul, smul_mul_smul_comm, ← pow_add,
    Nat.sub_add_cancel (Finset.mem_range.mp hi).le]

lemma sum_lt {B : Type} [NormedAddCommGroup B] [IsUltrametricDist B]
    (n : ℕ) {g : ℕ → B} {r : ℝ} (hr : 0 < r) (h : ∀ i < n, ‖g i‖ < r) :
    ‖∑ i ∈ Finset.range n, g i‖ < r := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
      (max_lt (ih (fun i hi => h i (by omega))) (h _ (by omega)))

omit [IsAlgClosed K] in
lemma coeff_bound (f : s.Ball ι K →ₐ[K] A) {a : A} {d : ℕ} {b : ℕ → s.Ball ι K}
    (sm : ∀ i < d, ‖b i‖ < 1)
    (e : a^d = ∑ i ∈ Finset.range d, f (b i) * a^i)
    (x : A →ₐ[K] K) : ‖x a‖ ≤ 1 := by
  by_contra! gt
  have pos : 0 < ‖x a‖ := zero_lt_one.trans gt
  have : ‖x (a^d)‖ < ‖x a‖^d := by
    rw [e, map_sum]
    refine sum_lt _ (pow_pos pos _) fun i hi => ?_
    rw [map_mul, norm_mul, map_pow, norm_pow]
    exact (mul_lt_of_lt_one_left (pow_pos pos _) ((s.point_le (x.comp f) _).trans_lt
      (sm i hi))).trans_le (pow_le_pow_right₀ gt.le hi.le)
  simp at this

omit [IsAlgClosed K] in
lemma test (f : s.Ball ι K →ₐ[K] A) (fin : f.Finite)
    {x y : A} (h : ∀ {B : Type} [CommRing B] [Algebra K B] [FiniteDimensional K B]
      (p : A →ₐ[K] B), p x = p y) : x = y := by
  have := W.noeth_of_finite (φ := f.toRingHom) fin
  refine finite_test (K := K) (fun m hm => ?_) fun p l => congrArg l (h p)
  have q := AlgHom.Finite.of_surjective _ (Ideal.Quotient.mkₐ_surjective K m)
  have b : (⊥ : Ideal (A ⧸ m)).IsMaximal := by
    let := Ideal.Quotient.field m
    infer_instance
  cases s with
  | rigid => exact T.finite_field b _ (q.comp fin)
  | dagger => exact W.finite_field b _ (q.comp fin)

lemma extend (f : s.Ball ι K →ₐ[K] A) (fin : f.Finite) (t : A) :
    ∃ g : s.Ball (Option ι) K →ₐ[K] A, g.Finite ∧ f.range ≤ g.range ∧ t ∈ g.range := by
  obtain ⟨u, ux, div⟩ := shift (ι := ι) (s := s) (K := K)
  obtain ⟨c, nc, d, b, small, e⟩ := small_coeff f fin u t
  let a := c • t
  let x : s.Ball (Option ι) K := s.X none
  let w := ∑ i ∈ Finset.range d, u (b i) * x^i
  let r := x^d-w
  have sw : ‖r-x^d‖ < 1 := by
    rw [show r-x^d = -w from sub_sub_cancel_left .., norm_neg]
    refine sum_lt _ zero_lt_one fun i hi => ?_
    have le : ‖x^i‖ ≤ 1 := (norm_pow_le ..).trans (by rw [s.norm_X, one_pow])
    exact (norm_mul_le ..).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) le).trans_lt (small i hi).2)
  choose q p ep using fun g => div d r g sw
  let k g := ∑ i ∈ Finset.range d, a^i * f (p g i)
  -- Verified on finite tests.
  have ok {B : Type} [CommRing B] [Algebra K B] [FiniteDimensional K B]
      (j : A →ₐ[K] B) :
      ∃ v : s.Ball (Option ι) K →ₐ[K] B,
        v x = j a ∧ (∀ z, v (u z) = j (f z)) ∧ ∀ z, j (k z) = v z := by
    have affB : Aff s K B := .of_finite
    let y (i : Option ι) := i.elim (j a) fun i => j (f (s.X i))
    have bound i (p : B →ₐ[K] K) : ‖p (y i)‖ ≤ 1 := by
      cases i with
      | none => exact coeff_bound f (fun i h => (small i h).1) e (p.comp j)
      | some i => exact Flavor.point_norm ((p.comp j).comp f) i
    obtain ⟨v, hv⟩ := free affB y bound
    have vx : v x = j a := hv none
    have vu : v.comp u = j.comp f := affB.hom_ext fun i => by
      rw [AlgHom.comp_apply, ux]
      exact hv _
    have vz z : v (u z) = j (f z) := DFunLike.congr_fun vu z
    have vr : v r = 0 := by
      unfold r w
      rw [map_sub, map_pow, vx, ← map_pow, e]
      simp only [map_sum, map_mul, map_pow, vz, vx, a, sub_self]
    refine ⟨v, vx, vz, fun z => ?_⟩
    conv_rhs => rw [ep z, map_add, map_mul, vr, zero_mul, zero_add]
    simp only [k, map_sum, map_mul, map_pow, vz, show v (s.X none) = _ from vx]
  let g : s.Ball (Option ι) K →ₐ[K] A := {
    toFun := k
    map_zero' := test f fin fun j => by
      obtain ⟨v, _, _, h⟩ := ok j
      rw [h, map_zero, map_zero]
    map_one' := test f fin fun j => by
      obtain ⟨v, _, _, h⟩ := ok j
      rw [h, map_one, map_one]
    map_add' x y := test f fin fun j => by
      obtain ⟨v, _, _, h⟩ := ok j
      rw [h, map_add, map_add, h, h]
    map_mul' x y := test f fin fun j => by
      obtain ⟨v, _, _, h⟩ := ok j
      rw [h, map_mul, map_mul, h, h]
    commutes' c := test f fin fun j => by
      obtain ⟨v, _, _, h⟩ := ok j
      rw [h, v.commutes, j.commutes] }
  have gx : g x = a := test f fin fun j => by
    obtain ⟨v, h, _, h'⟩ := ok j
    exact (h' _).trans h
  have gu : g.comp u = f := AlgHom.ext fun z => test f fin fun j => by
    obtain ⟨v, _, h, h'⟩ := ok j
    exact (h' _).trans (h _)
  refine ⟨g, .of_comp_finite (f := u) (gu.symm ▸ fin), ?_, c⁻¹ • x, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, DFunLike.congr_fun gu z⟩
  · change g _ = _
    rw [map_smul, gx, inv_smul_smul₀ nc]

public theorem of_finite_ball (f : s.Ball ι K →ₐ[K] A) (fin : f.Finite) :
    Aff s K A := by
  classical
  have step (S : Finset A) :
      ∃ (κ : Type) (_ : Finite κ) (g : s.Ball κ K →ₐ[K] A), g.Finite ∧
        f.range ≤ g.range ∧ ∀ a ∈ S, a ∈ g.range := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, inferInstance, f, fin, le_rfl, by simp⟩
    | @insert a S _ ih =>
      obtain ⟨_, _, g, hg, le, mem⟩ := ih
      obtain ⟨_, h, le', ma⟩ := extend g hg a
      refine ⟨_, inferInstance, _, h, le.trans le', fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl|bS
      · exact ma
      exact le' (mem _ bS)
  let := f.toRingHom.toAlgebra
  have : Module.Finite (s.Ball ι K) A := fin
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := s.Ball ι K) (M := A)
  obtain ⟨_, _, g, _, le, mem⟩ := step S
  refine Aff.of_ball g fun x => show x ∈ g.range from ?_
  have h := hS.symm.le (Submodule.mem_top (x := x))
  induction h using Submodule.span_induction with
  | mem _ h => exact mem _ h
  | zero => exact zero_mem _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | smul c _ _ h => exact mul_mem (le (show f c ∈ _ from ⟨_, rfl⟩)) h

public theorem of_finite {B : Type} [CommRing B] [Algebra K B]
    (h : Aff s K A) (f : A →ₐ[K] B) (fin : f.Finite) :
    Aff s K B := by
  obtain ⟨_, _, q, surj⟩ := h
  exact of_finite_ball (f.comp q) (fin.comp (.of_surjective _ surj))

omit [IsAlgClosed K] in
public theorem of_field_finite [FiniteDimensional K A] : Aff s K A := .of_finite

end Free

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids

open CategoryTheory TateAlgebra

namespace Space

variable {s : Flavor} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {X Y : Space s K}

/-- Nil-thickening of order 2. -/
structure Thick (f : X ⟶ Y) : Prop where
  surj : Function.Surjective f.algh
  sq : RingHom.ker f.algh ^ 2 = ⊥

lemma Thick.points {f : X ⟶ Y} (h : Thick f) (x : Y.Points) :
    ∃ y : X.Points, y.comp f.algh = x :=
  TateAlgebra.point_surj h.surj ⟨_, h.sq⟩ x

lemma Thick.plus {f : X ⟶ Y} (h : Thick f) {r : Y.A} :
    f.algh r ∈ X.plus ↔ r ∈ Y.plus :=
  ⟨fun h' y => by obtain ⟨x, rfl⟩ := h.points y; exact h' x,
    f.mem_plus⟩

lemma plus_scalar (X : Space s K) {c : K} (hc : ‖c‖ ≤ 1) :
    algebraMap K X.A c ∈ X.plus := fun x => by rw [x.commutes]; exact hc

lemma Thick.surj_plus {f : X ⟶ Y} (h : Thick f) : Function.Surjective f.plus := by
  rintro ⟨x, hx⟩
  obtain ⟨r, rfl⟩ := h.surj x
  exact ⟨⟨_, h.plus.mp hx⟩, rfl⟩

variable [CompleteSpace K]

instance : IsNoetherianRing X.A := X.aff.noetherian

lemma affine_bound (X : Space s K) (r : X.A) :
    ∃ B, ∀ x : X.Points, ‖x r‖ ≤ B := by
  obtain ⟨_, _, f, surj⟩ := X.aff
  obtain ⟨g, rfl⟩ := surj r
  exact ⟨_, fun x => s.point_le (x.comp f) g⟩

lemma scale (X : Space s K) {p : K} (hp : ‖p‖ < 1) (r : X.A) :
    ∃ n : ℕ, p^n • r ∈ X.plus := by
  obtain ⟨B, h⟩ := X.affine_bound r
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const B).eventually
    (ge_mem_nhds (by simp : 0 * B < (1 : ℝ)))).exists
  refine ⟨n, fun x => ?_⟩
  rw [map_smul, norm_smul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (h x) (by positivity)).trans hn

variable [IsAlgClosed K]

lemma max_point (m : Ideal X.A) (hm : m.IsMaximal) :
    ∃ x : X.Points, RingHom.ker x = m :=
  X.aff.exists_ker m hm

lemma unit {r : X.A} (h : ∀ x : X.Points, x r ≠ 0) : IsUnit r :=
  X.aff.isUnit h

lemma subsingleton (X : Space s K) (h : X.Points → False) : Subsingleton X.A :=
  subsingleton_of_zero_eq_one (isUnit_zero_iff.mp (unit fun x => (h x).elim))

lemma plus_unit {r : X.plus} : IsUnit r ↔ ∀ x : X.Points, ‖x r.val‖ = 1 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨t, h⟩ x
    have e : r.val*t.val = 1 := congrArg Subtype.val h
    refine le_antisymm (r.property x) ?_
    calc
      _ = ‖x r.val‖ * ‖x t.val‖ := by rw [← norm_mul, ← map_mul, e, map_one, norm_one]
      _ ≤ ‖x r.val‖ := mul_le_of_le_one_right (norm_nonneg _) (t.property x)
  · intro h
    have u : IsUnit r.val := unit fun x => norm_pos_iff.mp (by rw [h]; exact zero_lt_one)
    obtain ⟨t, e⟩ := isUnit_iff_exists_inv.mp u
    refine ⟨⟨t, fun x => ?_⟩, Subtype.ext e⟩
    rw [← one_mul ‖x t‖, show (1:ℝ) = ‖x r.val‖ from (h x).symm,
      ← norm_mul, ← map_mul, e, map_one, norm_one, h]

end Space

namespace Space

variable {s : Flavor} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {X Y : Space s K} {ι : Type} [Finite ι]

variable (s K ι) in
/-- Unit ball (with variables indexed by ι). -/
def ball : Space s K := .of (s.Ball ι K) .ball

variable [CompleteSpace K]

variable (s K) in
def coord (i : ι) : (ball s K ι).plus := ⟨s.X i, fun x => Flavor.point_norm x i⟩

def Hom.coords (f : X ⟶ ball s K ι) (i : ι) : X.plus :=
  f.plus (coord s K i)

lemma ball_ext {f g : X ⟶ ball s K ι} (h : ∀ i, f.coords i = g.coords i) : f = g :=
  hom_ext (X.aff.hom_ext (t := s) (fun i => congrArg Subtype.val (h i)))

@[simp] lemma coords_id (i : ι) :
    (𝟙 (ball s K ι) : _ ⟶ _).coords i = coord s K i := rfl

@[simp] lemma coords_comp (f : X ⟶ Y) (g : Y ⟶ ball s K ι) (i) :
    (f ≫ g).coords i = f.plus (g.coords i) := rfl

variable [IsAlgClosed K]

lemma exists_toBall (y : ι → X.plus) : ∃ f : X ⟶ ball s K ι, ∀ i, f.coords i = y i := by
  obtain ⟨g, hg⟩ := Free.free X.aff (fun i => (y i).val) (fun i => (y i).property)
  exact ⟨⟨g⟩, fun i => Subtype.ext (hg i)⟩

def toBall (y : ι → X.plus) : X ⟶ ball s K ι :=
  (exists_toBall y).choose

@[simp] lemma coords_toBall (y : ι → X.plus) (i) : (toBall y).coords i = y i :=
  (exists_toBall y).choose_spec i

lemma ball_smooth : (ball s K ι).Smooth := by
  intro _ _ i surj sq f
  have t : Thick i := ⟨surj, sq⟩
  choose y hy using fun j => t.surj_plus (f.coords j)
  exact ⟨toBall y, ball_ext (by simpa using hy)⟩

end Space

/-- Unit ball (with variables indexed by ι), in smooth affinoids. -/
def Sm.ball (s : Flavor) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsAlgClosed K] (ι : Type) [Finite ι] : Sm s K :=
  ⟨.ball s K ι, Space.ball_smooth⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids
