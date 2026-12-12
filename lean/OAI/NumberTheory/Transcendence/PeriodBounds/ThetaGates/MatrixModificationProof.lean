module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.SelectorInterpolation
import all OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.ThetaNorm

-- for the private SU pivot lemma in Factory

/-!
# Matrix surgery

Clear the meromorphic matrix by its denominator and use a triangular
surgery as in the Schanuel elliptic twist construction, but globally. Use the selector
functions for SL₂-kernel preparation which works simultaneously at
all half-lattice points.
-/

@[expose] public section
noncomputable section

open Metric Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis

lemma seeds_dense (τ) : Dense (seeds τ)ᶜ := (countable_range _).dense_compl (𝕜 := ℂ)

lemma seed_ext {τ} {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℂ → X}
    (a : Continuous f) (b : Continuous g) (h : ∀ z, z ∉ seeds τ → f z = g z) (z) : f z = g z :=
  closure_minimal (fun {z} m => h z m) (isClosed_eq a b) (seeds_dense τ z)

lemma theta_ne {τ z} (hz : z ∉ seeds τ) : theta τ z ≠ 0 := by
  intro he
  obtain ⟨v,rfl⟩ := (theta_zero ..).mp he
  refine hz ((seeds_Z ..).mpr ⟨(2:ℕ) • v, ?_⟩)
  rw [inc_nsmul]
  norm_num

lemma silk_one : SpecialUnitaryBlock 1 := ⟨one_mem _,Matrix.det_one⟩

lemma silk_kernel (A : Mat Bool) (h : A.det = 0) :
    ∃ V, SpecialUnitaryBlock V ∧ ∀ i, (A * V) i false = 0 := by
  obtain ⟨V,u,d,_,k⟩ := OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Factory.pivot
    (A.submatrix finTwoEquiv finTwoEquiv) (by rw [Matrix.det_submatrix_equiv_self,h])
  refine ⟨V.submatrix finTwoEquiv.symm finTwoEquiv.symm, ⟨?_,?_⟩, ?_⟩
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    change (star V).submatrix _ _ * _ = 1
    rw [Matrix.submatrix_mul_equiv,u.1]
    ext
    simp [Matrix.one_apply]
  · rw [Matrix.det_submatrix_equiv_self,d]
  · intro i
    rw [show A = (A.submatrix finTwoEquiv finTwoEquiv).submatrix finTwoEquiv.symm finTwoEquiv.symm
        by ext; simp, Matrix.submatrix_mul_equiv]
    exact k _

namespace Level

open ModularForm

/-! ## Clearing -/

variable (l : Level)

lemma old_Z (τ w p v) : l.old τ w p (Z τ v) = l.block w τ v p := by
  rw [old,block]
  split
  · rfl
  · ext; rw [Matrix.of_apply,raw_eq]

lemma old_zero (τ w z) : l.old τ w 0 z = 1 := ite_eq_left rfl

lemma old_shift (τ w p z t) :
    l.old τ w p (z + Z τ (inc t)) =
      Matrix.diagonal (fun σ => l.frequency (-t) (p,σ)) * l.old τ w p z := by
  obtain ⟨v,rfl⟩ : z ∈ range (Z τ) := (basis τ).surjective z
  rw [← Z_add, old_Z,old_Z,shift_block]

lemma old_holo (τ w p) {z} (hz : theta τ z ≠ 0) :
    DifferentiableAt ℂ (l.old τ w p) z := by
  unfold old
  by_cases h : p = 0
  · simp [h]
  · simp only [h,↓reduceIte]
    exact differentiableAt_matrix_iff.mpr fun _ _ => rawZ_holo hz ..

lemma clear_holo (τ w p) : Differentiable ℂ (l.cleared τ w p) :=
  fun _ => differentiableAt_matrix_iff.mpr fun _ _ => AnalyticAt.differentiableAt
    ((analytic_e (by fun_prop)).mul (analyticAt_const.mul
      (analytic_even _ analyticAt_const (by fun_prop))))

lemma clear_eq (τ w) {p} (hp : p ≠ 0) {z} (hz : theta τ z ≠ 0) :
    l.cleared τ w p z = theta τ z ^ 2 • l.old τ w p z := by
  ext σ j : 1
  rw [cleared,Matrix.of_apply,old, ite_eq_right hp, Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,rawZ]
  field_simp

def band (τ : ℍ) (w : l.Half) (p) :=
  ModularForm.eta τ ^ 3 * oddNorm τ ((2:ℝ) • w.val p)

lemma band_ne (τ w) {p} (hp : p ≠ 0) : l.band τ w p ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (eta_ne _)) ((odd_ne_iff ..).mpr (l.half_miss w hp))

lemma old_det (τ w) {p} (hp : p ≠ 0) (z) :
    (l.old τ w p z).det = l.band τ w p * (shell τ z / theta τ z^4) := by
  obtain ⟨v,rfl⟩ : z ∈ range (Z τ) := (basis τ).surjective z
  rw [old_Z,block,ite_eq_right hp,raw_det,band]
  conv_lhs =>
    lhs; lhs; rw [oddNorm,Z_double,
      show ((2:ℝ) • v) true * (2 * Z τ v) / 2 = (↑(4:ℕ)) * (v true * Z τ v / 2) by simp;ring,
      e_nat_mul]
  conv_lhs => rhs; rw [oddNorm]
  rw [shell]
  field_simp [e_ne,eta_ne]

lemma old_unit (τ w p) {z} (hz : z ∉ seeds τ) : IsUnit (l.old τ w p z) := by
  rcases eq_or_ne p 0 with rfl|hp
  · rw [old_zero]; exact isUnit_one
  rw [Matrix.isUnit_iff_isUnit_det,old_det _ _ _ hp]
  exact (mul_ne_zero (l.band_ne _ _ hp) (div_ne_zero ((shell_zero ..).not.mpr hz)
    (pow_ne_zero _ (theta_ne hz)))).isUnit

lemma clear_det (τ w) {p} (hp : p ≠ 0) (z) :
    (l.cleared τ w p z).det = l.band τ w p * shell τ z := by
  refine seed_ext (τ := τ) (l.clear_holo τ w p).continuous.matrix_det
    (continuous_const.mul (shell_entire τ).continuous) (fun z hz => ?_) z
  rw [clear_eq _ _ _ hp (theta_ne hz),Matrix.det_smul,old_det _ _ _ hp,
    Fintype.card_bool, ← pow_mul]
  field_simp [theta_ne hz]
  rw [Pi.mul_apply,mul_assoc]

lemma clear_zero (τ w) {p} (hp : p ≠ 0) (z) : (l.cleared τ w p z).det = 0 ↔ z ∈ seeds τ := by
  rw [clear_det _ _ _ hp,mul_eq_zero,or_iff_right (l.band_ne _ _ hp),shell_zero]

lemma clear_simple (τ w) {p} (hp : p ≠ 0) (z) (hz : z ∈ seeds τ) :
    deriv (fun t => (l.cleared τ w p t).det) z ≠ 0 ∧ l.cleared τ w p z ≠ 0 := by
  have d : deriv (fun t => (l.cleared τ w p t).det) z ≠ 0 := by
    rw [funext (l.clear_det τ w hp),deriv_const_mul _ (shell_entire τ z)]
    exact mul_ne_zero (l.band_ne _ _ hp) (shell_simple hz)
  refine ⟨d,fun h => d ?_⟩
  have a (i j) := ((l.clear_holo τ w p z).matrix_apply i j).hasDerivAt
  simp_rw [det_bool]
  refine Eq.trans (((a false false).mul (a true true)).sub ((a false true).mul (a true false))).deriv ?_
  simp [h]

lemma clear_kernel (τ w) {p} (hp : p ≠ 0) (a z) (hz : z ∈ seed τ a) (x) :
    l.cleared τ w p z *ᵥ x = 0 ↔ l.cleared τ w p (root τ a) *ᵥ x = 0 := by
  obtain ⟨t,rfl⟩ := hz
  let m z := e (-((t true:ℂ)^2 * τ/2) - t true*z + (t false+t true:ℂ)/2)
  let d σ := l.frequency (-t) (p,σ)
  have mn z : m z ≠ 0 := e_ne _
  have dn σ : d σ ≠ 0 := e_ne _
  have c := (l.clear_holo τ w p).continuous
  have cm : Continuous m := by unfold m e; fun_prop
  have shift z : l.cleared τ w p (z + Z τ (inc t)) =
      (m z)^2 • (Matrix.diagonal d * l.cleared τ w p z) := by
    refine seed_ext (τ := τ) (c.comp (continuous_id'.add continuous_const))
      ((cm.pow 2).smul (continuous_const.matrix_mul c)) ?_ z
    intro z hz
    have e : theta τ (z + Z τ (inc t)) = m z * theta τ z := by
      simpa [Z,inc,m] using theta_shift τ z (t false) (t true)
    have n : theta τ (z + Z τ (inc t)) ≠ 0 := e.symm ▸ mul_ne_zero (mn z) (theta_ne hz)
    change l.cleared τ w p (z + Z τ (inc t)) = (m z)^2 • (Matrix.diagonal d * l.cleared τ w p z)
    rw [l.clear_eq τ w hp n, l.clear_eq τ w hp (theta_ne hz),
      e,mul_pow,old_shift,mul_smul_comm,smul_smul]
  dsimp only
  rw [shift, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    smul_eq_zero_iff_right (pow_ne_zero _ (mn _))]
  simp [-Matrix.mulVec_mulVec,funext_iff,Matrix.mulVec_diagonal,dn]

lemma dyable (τ w) : ∃ V, AdmitsBlockPatch τ (l := l) w V := by
  have exists' (p : l.A) (a : Cell) :
      ∃ A, SpecialUnitaryBlock A ∧ (p = 0 → A = 1) ∧
        (p ≠ 0 → ∀ i, (l.cleared τ w p (root τ a) * A) i false = 0) := by
    rcases eq_or_ne p 0 with rfl|hp
    · exact ⟨1,silk_one,fun _ => rfl,fun h => (h rfl).elim⟩
    obtain ⟨A,u,k⟩ := silk_kernel _ ((l.clear_zero τ w hp _).mpr (seed_sub _ _ (root_mem τ a)))
    exact ⟨A,u,fun h => (hp h).elim,fun _ => k⟩
  choose V u e k using exists'
  exact ⟨V,u,fun a => e _ a rfl,fun hp a => k _ a hp⟩

end Level

/-! ## Dressing by elementary matrices -/

namespace Splice

open Matrix

local notation "lo" => transvection true false
local notation "hi" => transvection false true

-- Four-shear chart as in Schanuel.MatrixAction.Holomorphic: here do the last
-- shear separately (adjusted to keep the pivot uniformly nonzero).
lemma three (A : Mat Bool) (h : A.det = 1) (ne : A false true ≠ 0) :
    lo ((A true true - 1) / A false true) * hi (A false true) *
      lo ((A false false - 1) / A false true) = A := by
  rw [det_bool] at h
  ext i j
  cases i <;> cases j <;>
    simp [transvection,mul_apply] <;> field_simp <;> ring_nf
  linear_combination h

def word (r s t u : ℂ) := lo r * hi s * lo t * hi u

lemma pin (V : Mat Bool) (h : SpecialUnitaryBlock V) :
    ∃ x : ℂ, ‖x‖ ≤ 2 ∧ 1/2 ≤ ‖(V * hi x) false true‖ := by
  rcases le_or_gt (1/2) ‖V false true‖ with b|b
  · exact ⟨0,by simp,by simpa using b⟩
  have e (i j) := entry_norm_bound_of_unitary h.1 i j
  have a : 1 ≤ ‖V false false‖ + ‖V false true‖ := calc
    _ = ‖V false false * V true true - V false true * V true false‖ := by rw [← det_bool,h.2,norm_one]
    _ ≤ _ := (norm_sub_le ..).trans (by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (e ..))
        (mul_le_of_le_one_right (norm_nonneg _) (e ..)))
  refine ⟨2,by norm_num,?_⟩
  rw [mul_transvection_apply_same]
  have t := norm_sub_le (V false true + 2 * V false false) (V false true)
  rw [add_sub_cancel_left,norm_mul] at t
  norm_num at t
  linarith

def Small (V : Mat Bool) (x : ℂ) := ‖x‖ ≤ 8 ∧ (V = 1 → x = 0)

lemma four (V : Mat Bool) (h : SpecialUnitaryBlock V) :
    ∃ r s t u, Small V r ∧ Small V s ∧ Small V t ∧ Small V u ∧ word r s t u = V := by
  rcases eq_or_ne V 1 with rfl|n
  · exact ⟨0,0,0,0,by simp [Small,word]⟩
  obtain ⟨x,q,p⟩ := pin V h
  let A := V * hi x
  have d : A.det = 1 := by rw [det_mul,h.2,det_transvection_of_ne _ _ (by decide),one_mul]
  have g : 0 < ‖A false true‖ := lt_of_lt_of_le (by norm_num) p
  have eq := congrArg (· * hi (-x)) (three A d (norm_pos_iff.mp g))
  have e : A * hi (-x) = V := by
    dsimp only [A]
    rw [mul_assoc, transvection_mul_transvection_same _ _ (by decide)]; simp
  have b (i j) : ‖A i j‖ ≤ 3 := by
    have m := entry_norm_bound_of_unitary h.1 i
    dsimp only [A]
    cases j
    · rw [mul_transvection_apply_of_ne _ true _ false (by decide)]
      exact (m _).trans (by norm_num)
    rw [mul_transvection_apply_same]
    exact (norm_add_le ..).trans (by
      rw [norm_mul]
      linarith [m true,mul_le_of_le_one_right (norm_nonneg x) (m false)])
  have sm (i) : Small V ((A i i - 1) / A false true) := by
    refine ⟨?_, fun he => (n he).elim⟩
    rw [norm_div, div_le_iff₀ g]
    exact (norm_sub_le ..).trans (by rw [norm_one]; change 1/2 ≤ ‖A false true‖ at p; linarith [b i i])
  exact ⟨_,_,_,_,sm _,⟨(b ..).trans (by norm_num), fun he => (n he).elim⟩,
    sm _,⟨by rw [norm_neg]; linarith, fun he => (n he).elim⟩, eq.trans e⟩

lemma splice {I : Type} {V : I → Mat Bool} (h : ∀ i, SpecialUnitaryBlock (V i)) :
    ∃ L : List (Dye I), L.length ≤ 8 ∧ (∀ d ∈ L, ∀ i, Small (V i) (d.c i)) ∧
      ∀ i, (L.map (fun d => d.paint i)).prod = V i := by
  choose r s t u a b c d e using fun i => four _ (h i)
  refine ⟨[⟨true,false,by decide,r⟩, ⟨false,true,by decide,s⟩,
    ⟨true,false,by decide,t⟩, ⟨false,true,by decide,u⟩], by simp, ?_, ?_⟩
  · simp [a,b,c,d]
  · simpa [word,Dye.paint,mul_assoc] using e

end Splice

namespace Level

variable {l : Level} {τ : ℍ} {w : l.Half}

lemma patterned {V} (h : AdmitsBlockPatch τ w V) {ds} (P : Palette ds) {s : List Cell}
    (hs : s.Nodup) (p b) :
    mix (s.flatMap fun a => ds.map (h.patchOnSample a)) p b = if b ∈ s then V p b else 1 := by
  induction s with
  | nil => simp [mix]
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp hs
    rw [List.flatMap_cons,mix,List.filter_append,List.map_append,List.prod_append]
    unfold mix at ih
    rw [ih hs]
    rcases eq_or_ne a b with rfl|ne
    · simpa [AdmitsBlockPatch.patchOnSample,List.filter_map,Function.comp_def,ha,Dye.paint]
        using P.word ⟨_,h.bit p a⟩
    · simp [AdmitsBlockPatch.patchOnSample,List.filter_map,Function.comp_def,ne,ne.symm]

lemma patched {V} (h : AdmitsBlockPatch τ w V) {ds} (P : Palette ds) {D} (hd : 32 ≤ D) :
    let L := h.pattern ds
    L.map (·.num) = List.range L.length ∧ mix L = V ∧
      ∀ F, (∀ s ∈ L, Selector τ s.cell (F s.cell s.num) D) → Patch τ w D L F := by
  intro L'
  let L := Finset.univ.toList.flatMap (fun a => ds.map (h.patchOnSample a))
  have unroll : L' = L.zipIdx.map fun p => { p.1 with num := p.2 } := rfl
  have b' d (md : d ∈ L') : d.c 0 = 0 ∧ ∀ p, ‖d.c p‖ ≤ 8 := by
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp md
    have m : p.1 ∈ L := List.zipIdx_map_fst 0 L ▸ List.mem_map.mpr ⟨_,mp,rfl⟩
    obtain ⟨a,-,m⟩ := List.mem_flatMap.mp m
    obtain ⟨d,md,e⟩ := List.mem_map.mp m
    rw [← e]
    exact ⟨(P.coeff d md ⟨_,h.bit _ _⟩).2 (h.zero _), fun p => (P.coeff d md ⟨_,h.bit p _⟩).1⟩
  have e : mix L' = V := by
    funext p a
    have w : mix L p a = V p a := by simp [L,patterned h P (Finset.nodup_toList _)]
    rw [← List.zipIdx_map_fst 0 L] at w
    simpa only [unroll,mix,List.filter_map,List.map_map,Function.comp_def] using w
  refine ⟨?_, e, fun _ hf => ⟨?_, fun d md p => ((b' d md).2 p).trans (by linarith),
    fun d md => (b' d md).1, by rwa [e], hf⟩⟩
  · simp [unroll,Function.comp_def,List.range_eq_range']
  · have len : L.length ≤ 32 := by
      have := P.length
      simp [L,List.length_flatMap,Cell,Plane]
      omega
    rw [show L'.length = L.length by simp [unroll]]
    exact le_trans (by exact_mod_cast len) hd

/-! ## Meld -/

lemma meld_cons (d : l.Stitch) (L p F z) :
    meld (d::L) p F z = d.paint p (F d.cell d.num z) * meld L p F z := by simp [meld]

lemma meld_det (L : List l.Stitch) (p F z) : (meld L p F z).det = 1 := by
  induction L with
  | nil => simp [meld]
  | cons d L ih =>
    rw [meld_cons,Matrix.det_mul,ih,Dye.paint,Matrix.det_transvection_of_ne _ _ d.edge,one_mul]

lemma meld_holo (L : List l.Stitch) (p) {F} (hf : ∀ s ∈ L, Differentiable ℂ (F s.cell s.num)) :
    Differentiable ℂ (meld L p F) := by
  induction L with
  | nil => exact differentiable_const _
  | cons d L ih =>
    rw [funext (meld_cons d L p F)]
    intro z
    refine OAI.Analysis.DifferentiableAt.matrix_mul (differentiableAt_matrix_iff.mpr fun i j => ?_)
      (ih (fun s m => hf s (List.mem_cons_of_mem _ m)) _)
    simp [Dye.paint,Matrix.transvection,Matrix.single,Matrix.one_apply]
    specialize hf d (by simp)
    split_ifs <;> fun_prop

lemma node_eq (L : List l.Stitch) (p) {F a z}
    (h : ∀ s ∈ L, F s.cell s.num z = if s.cell = a then 1 else 0) :
    meld L p F z = mix L p a := by
  induction L with
  | nil => simp [meld,mix]
  | cons d L ih =>
    rw [meld_cons,ih (fun s m => h s (List.mem_cons_of_mem _ m)),h d (by simp)]
    by_cases e : d.cell = a <;> simp [mix,e,Dye.paint]

lemma meld_zero {L : List l.Stitch} (h : ∀ d ∈ L, d.c 0 = 0) (F z) :
    meld L 0 F z = 1 := by
  induction L with
  | nil => simp [meld]
  | cons d L ih =>
    rw [meld_cons,ih (fun d m => h d (List.mem_cons_of_mem _ m))]
    simp [Dye.paint,h d (by simp)]

/-! ## Divide the first column -/

lemma undo (τ) {A : ℂ → Mat Bool} (h : Differentiable ℂ A)
    (ker : ∀ z ∈ seeds τ, ∀ i, A z i false = 0) :
    ∃ G : ℂ → Mat Bool, Differentiable ℂ G ∧
      ∀ z, A z = G z * Matrix.diagonal (fun j => if j then 1 else shell τ z) := by
  let f (i) (z) := A z i false
  have k (i z) (hz : shell τ z = 0) : f i z = 0 := ker _ ((shell_zero ..).mp hz) i
  refine ⟨fun z => Matrix.of fun i j => if j then A z i j else button (f i) (shell τ) z,
    fun z => differentiableAt_matrix_iff.mpr (fun i j => ?_), fun z => ?_⟩
  · cases j
    · exact button_entire (fun z => (h z).matrix_apply _ _) (shell_entire _) (k i)
        (fun _ hz => shell_simple ((shell_zero ..).mp hz)) z
    · exact (h z).matrix_apply _ _
  · ext i j : 1
    rw [Matrix.mul_diagonal]
    cases j
    · exact (button_mul _ _ (k i) z).symm
    · simp

variable {L : List l.Stitch} {F : Cell → ℕ → ℂ → ℂ} {D : ℝ}

lemma det_undo {p} (hp : p ≠ 0) {g : ℂ → Mat Bool} (cg : Continuous g)
    (split : ∀ z, l.cleared τ w p z * meld L p F z =
      g z * Matrix.diagonal (fun j => if j then 1 else shell τ z)) (z) :
    (g z).det = l.band τ w p := by
  refine seed_ext (τ := τ) cg.matrix_det continuous_const ?_ z
  intro z hz
  have d := congrArg Matrix.det (split z).symm
  rw [Matrix.det_mul, Matrix.det_diagonal, Fintype.prod_bool,
    Matrix.det_mul,meld_det,l.clear_det τ w hp] at d
  exact mul_right_cancel₀ ((shell_zero ..).not.mpr hz) (by simpa using d)

lemma Patched.det_band {G} (g : Patched τ w L F G) {p} (hp : p ≠ 0) (z) :
    (G p z).det = l.band τ w p :=
  det_undo hp (g.entire p).continuous (g.split hp) z

lemma Patch.works (h : Patch τ w D L F) : ∃ G, Patched τ w L F G := by
  have holo p := meld_holo L p (fun a m => (h.select a m).entire)
  have node p a {z} (hz : z ∈ seed τ a) :=
    node_eq L p (fun b m => (h.select b m).values a hz)
  have ex (p : l.A) : ∃ g : ℂ → Mat Bool, Differentiable ℂ g ∧ (p = 0 → ∀ z, g z = 1) ∧
      (p ≠ 0 → ∀ z, l.cleared τ w p z * meld L p F z =
        g z * Matrix.diagonal (fun j => if j then 1 else shell τ z)) := by
    rcases eq_or_ne p 0 with rfl|hp
    · exact ⟨_,differentiable_const _, fun _ _ => rfl,fun ne => (ne rfl).elim⟩
    obtain ⟨g,c,e⟩ := undo τ
      (fun z => (l.clear_holo τ w p z).matrix_mul (holo p z)) (fun z hz i => by
        obtain ⟨a,m⟩ := (seeds_iff ..).mp hz
        rw [node p a m]
        exact congrFun ((l.clear_kernel τ w hp a z m (fun j => mix L p a j false)).mpr
          (funext (h.spin.ker hp a))) i)
    exact ⟨g,c,fun he => (hp he).elim, fun _ => e⟩
  choose G dg e split using ex
  have u p z : IsUnit (G p z) := by
    rcases eq_or_ne p 0 with rfl|hp
    · rw [e 0 rfl]; exact isUnit_one
    rw [Matrix.isUnit_iff_isUnit_det, det_undo hp (dg p).continuous (split p hp)]
    exact (l.band_ne _ _ hp).isUnit
  exact ⟨G,holo, fun p => meld_det L p F,node,dg,
    fun p z => (dg p z).matrix_inv (u p z),u,e 0 rfl,fun hp => split _ hp⟩

end Level

lemma stitches : UnitaryFactorizations where
  elementary := by
    obtain ⟨L,len,b,e⟩ := Splice.splice (fun v : Level.Sample => v.2)
    exact ⟨L,len,b,e⟩
  old τ l := l.old_Z τ
  clear τ l w _ hp := ⟨l.clear_holo τ w _,fun _ => l.clear_eq τ w hp, l.clear_zero τ w hp,
    l.clear_simple τ w hp,l.clear_kernel τ w hp⟩
  dyable τ l := l.dyable τ
  patch := Level.patched
  works := Level.Patch.works

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
