module

public import Mathlib.Topology.Instances.AddCircle.Real
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Grid

/-!
# Generators of grid implementations

Fractional-part models. We use torus coordinates for the pointwise estimates:
modulo 1 the estimates are exact or near-exact at *all* sites, recovering
the required tracking by taking the output away from cube edges.

For the elementary shear we get a bit more: we can still change the shear
coefficient by the mesh size, without changing the permutation. This will
be useful to implement all unit-determinant maps near a given one with a
single permutation (neighborhood may depend on radius).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Cube
open Set Matrix Filter

variable {ι : Type}

/-- Reduction to the circle. -/
def modOne : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _

lemma modOne_fract (z : ℝ) : modOne (Int.fract z) = modOne z :=
  AddCircle.coe_fract z

lemma modOne_inj {x y : ℝ} (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1) :
    modOne x = modOne y → x = y :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
    (by simpa using hx) (by simpa using hy)).mp

lemma modOne_site [Digit] {n : ℕ} (x : box ι n) (i : ι) :
    modOne (x.site i) = ZMod.toAddCircle (x i) := by
  rw [site_div,ZMod.toAddCircle_apply]
  rfl

variable [Fintype ι]

open scoped Classical in
/-- Thresholds to read floors of coordinates in [-M,M]. -/
def levels (ι : Type) [Fintype ι] (M : ℝ) : Finset (Wall ι) :=
  (Finset.univ ×ˢ Finset.Icc ⌊-M⌋ ⌊M⌋).image fun ik => Wall.face ik.1 ik.2

lemma SamePiece.floor_le {x y : ι → ℝ} {M : ℝ}
    (h : SamePiece (levels ι M) x y) {i : ι} (hx : |x i| ≤ M) :
    ⌊x i⌋ ≤ ⌊y i⌋ := by
  have h' := h (Wall.face i ⌊x i⌋) (by
    classical
    refine Finset.mem_image.mpr ⟨(i,⌊x i⌋), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    obtain ⟨lo,hi⟩ := abs_le.mp hx
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono lo,Int.floor_mono hi⟩)
  exact Int.le_floor.mpr (not_lt.mp (h'.not.mp (not_lt.mpr (Int.floor_le _))))

lemma SamePiece.floor_eq {x y : ι → ℝ} {M : ℝ}
    (h : SamePiece (levels ι M) x y) {i : ι} (hx : |x i| ≤ M) (hy : |y i| ≤ M) :
    ⌊x i⌋ = ⌊y i⌋ := (h.floor_le hx).antisymm (h.symm.floor_le hy)

def wrap (g : Matrix ι ι ℝ) (b x : ι → ℝ) : ι → ℝ :=
  fun i => Int.fract ((g *ᵥ x + b) i)

lemma wrap_zero (g : Matrix ι ι ℝ) : wrap g 0 = reduced g := by
  ext; simp [wrap,reduced]

lemma wrap_mem (g : Matrix ι ι ℝ) (b x : ι → ℝ) : wrap g b x ∈ half ι :=
  fun _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

variable [DecidableEq ι]

structure WrapData (M : ℝ) (g : Matrix ι ι ℝ) (b : ι → ℝ) : Prop where
  det : |g.det| = 1
  bounded : ∀ x ∈ half ι, ∀ i, |(g *ᵥ x + b) i| ≤ M
  separates : ∀ x ∈ half ι, ∀ y ∈ half ι,
    (∀ i, modOne ((g *ᵥ x) i) = modOne ((g *ᵥ y) i)) → x = y

lemma WrapData.model {M : ℝ} {g : Matrix ι ι ℝ} {b : ι → ℝ} (h : WrapData M g b) :
    ∃ s, s.card ≤ (levels ι M).card ∧ Model s g (wrap g b) := by
  refine ⟨pull _ (linear_surj' h.det) b, card_pull,
    ⟨fun x _ => wrap_mem g b x, ?_, ?_⟩⟩
  · intro x hx y hy e
    refine h.separates x (off_half hx) y (off_half hy) fun i => ?_
    simpa only [wrap,modOne_fract,Pi.add_apply,map_add,add_left_inj]
      using congrArg modOne (congrFun e i)
  · intro x hx y hy hxy
    rw [mulVec_sub]
    funext i
    rw [Pi.sub_apply,Pi.sub_apply,wrap,wrap,Int.fract,Int.fract]
    have : SamePiece (levels ι M) (g *ᵥ x + b) (g *ᵥ y + b) := hxy.pull
    rw [this.floor_eq (h.bounded x (off_half hx) i) (h.bounded y (off_half hy) i)]
    simp only [Pi.add_apply]; abel

variable [Digit]

def NearWrap (g : Matrix ι ι ℝ) (b : ι → ℝ) {n : ℕ} (p : Equiv.Perm (box ι n)) : Prop :=
  ∀ x : box ι n, ∃ z : ι → ℝ, ‖z‖ ≤ 2 * mesh n ∧
    ∀ i, modOne ((g *ᵥ x.site + b) i) = modOne (((p x).site + z) i)

lemma records (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℝ) :
    ∃ K, ∀ {g : Matrix ι ι ℝ} {b}, WrapData M g b →
      ∃ s, ∀ {n} {p : Equiv.Perm (box ι n)},
        NearWrap g b p → Tracks K s g (wrap g b) p := by
  obtain ⟨K,hK⟩ := (certify (ι := ι) (levels ι M).card 2 (brim_decay ι 0 2)).exists
  refine ⟨K,fun {g b} h => ?_⟩
  obtain ⟨s,hs,hm⟩ := h.model
  refine ⟨s,fun {n p} hp => hK hm (by exact_mod_cast hs) ?_⟩
  have e : ((∅ : Finset (Wall ι)).card : ℝ) ≤ 0 := by simp
  refine ((brim_most e 2).equiv p).mono fun x hx _ => ?_
  obtain ⟨z,hz,near⟩ := hp x
  have d : dist ((p x).site + z) (p x).site ≤ 2 * mesh n := by simpa using hz
  have good := off_half (hx (a := (p x).site + z)
    (Metric.mem_closedBall.mpr (by simpa using d)))
  have eq : wrap g b x.site = (p x).site + z :=
    funext fun i => modOne_inj (wrap_mem _ _ _ i) (good i)
      ((modOne_fract _).trans (near i))
  rwa [eq,dist_comm]

/-! ### Integral matrices -/

section Integral

def extend (g : Matrix ι ι ℤ) : Matrix ι ι ℝ := g.map (Int.castRingHom ℝ)

omit [DecidableEq ι] [Digit] in
lemma integral_hom {R : Type} [CommRing R] (g : Matrix ι ι ℤ)
    (f : R →+ UnitAddCircle) (x : ι → R) (i : ι) :
    f ((g.map (Int.castRingHom R) *ᵥ x) i) = ∑ j, g i j • f (x j) := by
  simp only [mulVec,dotProduct,map_apply,Int.coe_castRingHom,← zsmul_eq_mul,map_sum,map_zsmul]

omit [DecidableEq ι] [Digit] in
lemma modOne_integral (g : Matrix ι ι ℤ) (x : ι → ℝ) (i : ι) :
    modOne ((extend g *ᵥ x) i) = ∑ j, g i j • modOne (x j) := integral_hom g modOne x i

omit [Digit] in
lemma wrap_int {g : Matrix ι ι ℤ} (hg : IsUnit g.det) :
    ∃ M, WrapData M (extend g) 0 := by
  refine ⟨‖linear (extend g)‖, ?_, ?_, ?_⟩
  · change |((Int.castRingHom ℝ).mapMatrix g).det| = 1
    rw [← RingHom.map_det]
    rcases Int.isUnit_iff.mp hg with h|h <;> simp [h]
  · intro x hx i
    rw [add_zero,← linear_apply,← Real.norm_eq_abs]
    apply (norm_le_pi_norm _ i).trans
    exact ((linear _).le_opNorm x).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_half hx))
  · intro x hx y hy e
    funext i
    refine modOne_inj (hx i) (hy i) ?_
    have inv (z : ι → ℝ) : extend g⁻¹ *ᵥ extend g *ᵥ z = z := by
      rw [mulVec_mulVec,extend,extend,← Matrix.map_mul,nonsing_inv_mul _ hg,
        Matrix.map_one _ (map_zero _) (map_one _),one_mulVec]
    rw [← inv x, ← inv y, modOne_integral, modOne_integral]
    simp_rw [e]

omit [DecidableEq ι] in
lemma integral_site (g : Matrix ι ι ℤ) {n : ℕ} (x : box ι n) :
    (show box ι n from (Region.radius n).op g x).site =
      wrap (extend g) 0 x.site := by
  funext i
  refine modOne_inj (site_mem _ i) (wrap_mem _ _ _ i) ?_
  rw [wrap,add_zero,modOne_fract,modOne_integral]
  simp_rw [modOne_site]
  erw [modOne_site, Region.op_eq]
  exact integral_hom (R := Word (Region.radius n)) g ZMod.toAddCircle x i

lemma integral {g : Matrix ι ι ℤ} (hg : IsUnit g.det) :
    let G := g.map (Int.castRingHom ℝ)
    |G.det| = 1 ∧ ∃ K s, ∀ n : ℕ,
      let p : Equiv.Perm (box ι n) := ((Region.radius n).aut hg).toEquiv
      Tracks K s G (reduced G) p ∧ ∀ x, (p x).site = reduced G x.site := by
  obtain ⟨M,h⟩ := wrap_int hg
  obtain ⟨K,hK⟩ := records ι M
  obtain ⟨s,hs⟩ := hK h
  intro G
  refine ⟨h.det,K,s,fun n => ?_⟩
  intro p
  rw [← wrap_zero]
  have eq (x) : (p x).site = wrap G 0 x.site := integral_site ..
  refine ⟨hs (fun x => ⟨0,?_,fun i => ?_⟩), eq⟩
  · simpa using (mesh_pos n).le
  · simp only [eq,add_zero,wrap,modOne_fract,extend,G]

lemma iintegral {g : Matrix ι ι ℤ} (hg : IsUnit g.det) :
    ∃ K, ∀ n : ℕ,
      Implements K (extend g) ((Region.radius n).aut hg).toEquiv := by
  obtain ⟨h,K,s,hs⟩ := integral hg
  obtain ⟨L,hL⟩ := (implement ι K).exists
  exact ⟨L,fun n => hL h (hs n).1⟩

lemma iperm (e : ι ≃ ι) :
    ∃ K, ∀ n : ℕ,
      Implements K ((1 : Matrix ι ι ℝ).submatrix e.symm id)
        ((radial n).relabel e).toEquiv := by
  let g := (1 : Matrix ι ι ℤ).submatrix e.symm id
  have hg : IsUnit g.det := by simp [g,det_permute]
  obtain ⟨K,hK⟩ := iintegral hg
  refine ⟨K, fun n => ?_⟩
  have E : extend g = (1 : Matrix ι ι ℝ).submatrix e.symm id := by
    ext; simp [extend,g,one_apply]
  have P : ((Region.radius n).aut hg).toEquiv = ((radial n).relabel e).toEquiv := by
    apply Equiv.ext
    intro x
    funext i
    refine (show ((Region.radius n).aut hg).toEquiv x i = x (e.symm i)
      from congrFun ((Region.radius n).op_one x) (e.symm i)).trans ?_
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    exact (DigitBand.relabel_apply e (radial n) x j).symm
  simpa only [E,P] using hK n

end Integral

/-! ### Translations -/

lemma translate (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ K, ∀ n : ℕ, ∀ z : box ι n, Implements K 1 (Equiv.addRight z) := by
  obtain ⟨K,hK⟩ := records ι 2
  obtain ⟨L,hL⟩ := (implement ι K).exists
  refine ⟨L,fun n z => ?_⟩
  have h : WrapData 2 1 z.site := by
    constructor
    · simp
    · intro x hx i
      obtain ⟨a,b⟩ := hx i
      obtain ⟨c,d⟩ := site_mem z i
      rw [one_mulVec,Pi.add_apply,abs_le]
      constructor <;> linarith
    · intro x hx y hy e
      exact funext fun i => modOne_inj (hx i) (hy i) (by simpa using e i)
  obtain ⟨_,hs⟩ := hK h
  refine hL h.det (hs (fun x => ⟨0,?_,?_⟩))
  · simpa using (mesh_pos n).le
  · intro i
    rw [one_mulVec,Pi.add_apply,map_add,add_zero]
    simp only [modOne_site]
    exact (map_add _ _ _).symm

lemma ione (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ K, ∀ n : ℕ, Implements K 1 (Equiv.refl (box ι n)) := by
  obtain ⟨K,hK⟩ := translate ι
  refine ⟨K,fun n => ?_⟩
  have eq : Equiv.addRight (0 : box ι n) = Equiv.refl _ :=
    Equiv.ext fun x => add_zero x
  rw [← eq]
  exact hK ..

/-! ### Shears -/

variable {i j : ι}

section
omit [Digit]

lemma trans_vec (c : ℝ) (x : ι → ℝ) (k : ι) :
    (transvection i j c *ᵥ x) k = x k + if k = i then c * x j else 0 := by
  simp [transvection,add_mulVec,single_mulVec,Function.update_apply]

omit [Fintype ι] [DecidableEq ι] in
lemma abs_half {x : ι → ℝ} (hx : x ∈ half ι) (i : ι) : |x i| ≤ 1 :=
  (abs_of_nonneg (hx i).1).trans_le (hx i).2.le

lemma wrap_trans (h : i ≠ j) {M c : ℝ} (hc : |c| ≤ M) :
    WrapData (1+M) (transvection i j c) 0 where
  det := by rw [det_transvection_of_ne i j h,abs_one]
  bounded x hx k := by
    rw [add_zero,trans_vec]
    refine (abs_add_le ..).trans (add_le_add (abs_half hx _) ?_)
    split
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_half hx j)).trans hc
    · exact (abs_zero.trans_le (abs_nonneg _)).trans hc
  separates x hx y hy e := by
    simp only [trans_vec,map_add] at e
    have eq : x j = y j := modOne_inj (hx j) (hy j) (by simpa [h.symm] using e j)
    simp only [eq,add_left_inj] at e
    exact funext fun k => modOne_inj (hx k) (hy k) (e k)

end

def twill (h : i ≠ j) (c : ℝ) (n : ℕ) : Equiv.Perm (box ι n) :=
  Equiv.ofBijective (fun x => x + Pi.single i (round (c * (x j).val)))
    (Finite.injective_iff_bijective.mp (by
      intro x y e
      have := congrFun e j
      dsimp only at this
      rw [Pi.add_apply,Pi.add_apply,Pi.single_eq_of_ne h.symm,
        Pi.single_eq_of_ne h.symm] at this
      have : x j = y j := add_right_cancel this
      simpa only [this,add_left_inj] using e))

lemma twill_apply (h : i ≠ j) (c : ℝ) {n : ℕ} (x : box ι n) :
    twill h c n x = x + Pi.single i (round (c * (x j).val)) := rfl

lemma near_twill (h : i ≠ j) {n : ℕ} {c d : ℝ} (hcd : |c - d| ≤ mesh n) :
    NearWrap (transvection i j c) 0 (twill h d n) := by
  intro x
  let r := d * (x j).val
  let e := c * x.site j - round r * mesh n
  refine ⟨Pi.single i e, ?_, ?_⟩
  · rw [Pi.norm_single,Real.norm_eq_abs]
    have : e = (c-d) * x.site j + (r - round r) * mesh n := by
      have site : x.site j = (x j).val * mesh n := site_eq ..
      dsimp only [e,r]
      rw [site]; ring
    rw [this,two_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_pos (mesh_pos n)]
    refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _)
      (abs_half (site_mem x) _)).trans hcd) ?_
    exact mul_le_of_le_one_left (mesh_pos n).le ((abs_sub_round _).trans (by norm_num))
  · intro k
    rw [add_zero,trans_vec,map_add,modOne_site,Pi.add_apply,map_add,modOne_site,twill_apply,
      Pi.add_apply]
    by_cases hk : k = i
    · subst k
      rw [ite_eq_left rfl,Pi.single_eq_same, Pi.single_eq_same]
      have : ZMod.toAddCircle (round r : ZMod (pitch n)) = modOne (round r * mesh n) := by
        rw [ZMod.toAddCircle_intCast,pitch_mesh,mul_one_div]
        rfl
      rw [map_add]; erw [this]
      dsimp only [e]
      rw [map_sub]
      abel
    · rw [ite_eq_right hk, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk,add_zero]

lemma twill_codes (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℝ) :
    ∃ K, ∀ {i j : ι} (h : i ≠ j) {c : ℝ}, |c| ≤ M →
      let g := transvection i j c
      |g.det| = 1 ∧ ∃ s, ∀ (n : ℕ) (d : ℝ), |c - d| ≤ mesh n →
        Tracks K s g (reduced g) (twill h d n) := by
  obtain ⟨K,hK⟩ := records ι (1+M)
  refine ⟨K,fun {i j} h {c} hc => ?_⟩
  have w := wrap_trans h hc
  obtain ⟨s,hs⟩ := hK w
  refine ⟨w.det,s,fun n d hcd => ?_⟩
  rw [← wrap_zero]
  exact hs (near_twill h hcd)

end OAI.NumberTheory.Transcendence.PeriodBounds.Cube
