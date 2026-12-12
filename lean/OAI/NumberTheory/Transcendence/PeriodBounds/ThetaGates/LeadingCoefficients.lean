module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ThetaMatrix
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.SiegelOrders
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MeshEstimates

/-!
# Leading coefficients: matrix columns

The sum of column orders can be read off as
the lowest formal order of the determinant: the column minima
admit an opposite-row witness (`opposite`).

On determinant terms, the half-sum bijection
matches exponents and coefficients separately; in particular
it identifies that lowest order in terms of scalar `S` orders,
and likewise it gives the initial coefficient.
Cf. scalar series treatment (Peak) including the product route
to noncancellation there.
-/

@[expose] public section
noncomputable section

open Metric Filter Set UpperHalfPlane
open scoped Matrix Topology

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open Function.Periodic PadicLogarithms.Torus
open scoped Matrix.Norms.Elementwise

/-! ## Matching pairs -/

-- As in Bloom, addition_norm.
private lemma half_series (τ v w j n m) :
    sign j * ((rowFace v w false j).series τ n * (rowFace v w true (!j)).series τ m) =
      (doubleFace v).series τ (halfForward (j,n,m)).1 *
        (doubleFace w).series τ (halfForward (j,n,m)).2 := by
  simp only [rowFace,doubleFace,even_term,odd_term]
  rw [mul_mul_mul_comm (e _),mul_mul_mul_comm (e _) (thetaTerm ..),mul_left_comm]
  have p : v + sign false • w = v+w := by simp [sign]
  have q : v + sign true • w = v-w := by simp [sign,sub_eq_add_neg]
  rw [p,q,Z_add,Z_sub,Z_double,Z_double,half_original,← e_add,← e_add]
  congr 2
  simp
  ring

private lemma identify {r s : ℝ} {a b : ℂ} (hb : b ≠ 0)
    (eq : ∀ τ : ℍ, a * e (r * τ) = b * e (s * τ)) :
    r = s ∧ a = b := by
  have h := eq ⟨(I:ℂ) + I, add_pos I.2 I.2⟩
  change _ * e (_ * ((I:ℂ) + I)) = _ * e (_ * ((I:ℂ) + I)) at h
  rw [mul_add,mul_add,e_add,e_add,
    ← mul_assoc,eq,mul_assoc] at h
  have p := mul_left_cancel₀ (e_ne _) (mul_left_cancel₀ hb h)
  have n := congrArg norm p
  rw [norm_e,norm_e,Real.exp_injective.eq_iff,neg_inj,
    mul_right_inj' (by positivity : 2 * Real.pi ≠ 0)] at n
  exact ⟨by simpa using n, mul_right_cancel₀ (e_ne _) ((eq I).trans (by rw [p]))⟩

private lemma transport (v w i) :
    let a := doubleFace v
    let b := doubleFace w
    let s := (halfForward i).1
    let t := (halfForward i).2
    crossDegree v w i = a.degree s + b.degree t ∧
    crossCoeff v w i = a.coeff s * b.coeff t := by
  obtain ⟨j,n,m⟩ := i
  dsimp only
  refine identify (mul_ne_zero ((odd_good _).coeff _) ((odd_good _).coeff _)) (fun τ => ?_)
  simp only [crossDegree,crossCoeff,Complex.ofReal_add,add_mul,e_add]
  rw [mul_assoc, mul_mul_mul_comm _ _ (e _), mul_mul_mul_comm ((doubleFace v).coeff _)]
  exact half_series ..

private lemma FaceTerms.Good.le {a : FaceTerms} {f} (h : a.Good f) (n : ℤ) :
    a.low ≤ a.degree n := h.low.2 (mem_range_self _)

private lemma double_good (v) : (doubleFace v).Good (fun τ => oddNorm τ ((2:ℝ) • v)) := odd_good _

private lemma cross_low (v w) :
    IsLeast (range (crossDegree v w)) ((doubleFace v).low + (doubleFace w).low) := by
  obtain ⟨n,hn⟩ := (double_good v).low.1
  obtain ⟨m,hm⟩ := (double_good w).low.1
  obtain ⟨i,hi⟩ := half_bij.surjective (n,m)
  refine ⟨⟨i,by rw [(transport ..).1,hi,hn,hm]⟩, ?_⟩
  rintro _ ⟨i,rfl⟩
  rw [(transport ..).1]
  exact add_le_add ((double_good v).le _) ((double_good w).le _)

private lemma paired {a b : ℤ → ℂ} {x y : ℂ} (h : HasSum a x) (k : HasSum b y) :
    HasSum (fun i => a (halfForward i).1 * b (halfForward i).2) (x*y) :=
  (Equiv.ofBijective _ half_bij).hasSum_iff.mpr (pair_sums h k)

private lemma cross_initial (v w) : HasSum
    (fun i => if crossDegree v w i = (doubleFace v).low + (doubleFace w).low
      then crossCoeff v w i else 0)
    ((doubleFace v).initial * (doubleFace w).initial) := by
  refine (paired (double_good v).tie.hasSum (double_good w).tie.hasSum).congr_fun fun i => ?_
  rw [(transport ..).1, (transport ..).2, FaceTerms.tie, FaceTerms.tie]
  have := (double_good v).le (halfForward i).1
  have := (double_good w).le (halfForward i).2
  grind

/-! ## Columns -/

lemma clear_twice {d x} (h : Clear d x) : Clear d (2*x) :=
  two_mul x ▸ h.add h

namespace Level

variable (l : Level)

lemma coord_not_mem (b f) : l.coord b f ∉ range inc := by
  rintro ⟨z,h⟩
  exact l.double_not_mem b f ⟨z+z, by rw [inc_add,h,two_smul]⟩

lemma odd_grid (b f τ) : oddNorm τ (l.coord b f) ≠ 0 :=
  (odd_ne_iff ..).mpr (l.coord_not_mem b f)

variable (b : Frame) (w : l.Half) (f : l.F) {p : l.A}

lemma half_add (hp : p ≠ 0) :
    ∃ z, (2:ℝ) • w.val p = frac p + inc z :=
  (w.double p hp).imp fun _ h => by rw [h,add_sub_cancel]

lemma half_gap (hp : p ≠ 0) :
    gap ((2:ℝ) • w.val p) = gap (frac p) :=
  let ⟨_,h⟩ := l.half_add w hp
  h ▸ gap_shift ..

lemma half_miss (hp : p ≠ 0) :
    (2:ℝ) • w.val p ∉ range inc := by
  rw [← gap_pos, l.half_gap w hp]
  have := NeZero.pos l.N
  exact lt_of_lt_of_le (by positivity) (freq_gap hp)

/-- A common denominator for labels. -/
def joint : ℕ := 12*l.N*l.M

lemma even_joint : 2 ∣ l.joint := ⟨6*l.N*l.M, by unfold joint; ring⟩

lemma clear_coord (i) : Clear l.joint (l.coord b f i) := by
  refine Cleared.mono (clear_mk (n := 3*l.M) (l.code b f i) ?_)
    ⟨4*l.N, by unfold joint; ring⟩
  push_cast
  exact congrFun (l.code_eq b f) i

lemma clear_frac (p : l.A) (i) : Clear l.N (frac p i) :=
  clear_mk (token p i) (congrFun ((frac_scale p).trans (inc_token p).symm) i)

lemma clear_half (hp : p ≠ 0) (i) : Clear l.joint (w.val p i) := by
  obtain ⟨z,h⟩ := l.half_add w hp
  refine Cleared.mono (.absorb (n := l.N) (m := 2) ?_) ⟨6*l.M, by unfold joint; ring⟩
  push_cast
  change Clear _ (((2:ℝ) • w.val p) i)
  rw [h]
  exact (l.clear_frac _ _).add (.of_mem (intCast_mem _ _))

lemma clear_r {v : Plane ℝ} (h : Clear l.joint (v true)) (j : Bool) :
    (columnLeadingTerms v j).Whole l.den := by
  have c : Clear l.joint (v true + (j.toNat - 1:ℝ)/2) :=
    h.add ((clear_mk (j.toNat - 1) (by push_cast; ring)).mono l.even_joint)
  intro n
  have t : Clear l.den (1/24) :=
    (clear_mk (n := 24) 1 (by norm_num)).mono (dvd_mul_right ..)
  have h := (clear_twice (deg_cleared c n)).add t
  change Whole _ ((v true + (j.toNat:ℝ)/2 + n)^2 - 1/24)
  rw [show _ - 1/24 = 2 * ((v true + ((j.toNat:ℝ) - 1)/2 + 1/2 + n)^2/2 - 1/24)
    + 1/24 by ring]
  exact h.mem_bot

lemma cross_sum (τ : ℍ) (hp : p ≠ 0) :
    let v := l.coord b f
    let z := w.val p
    HasSum (fun i => crossCoeff v z i * e (crossDegree v z i * τ))
      ((l.block w τ v p).det * oddNorm τ v ^ 4 * etaUnit τ ^ 2) := by
  intro v z
  rw [block,ite_eq_right hp,raw_det,div_mul_cancel₀ _ (pow_ne_zero _ (l.odd_grid b f τ)),
    pow_two,mul_mul_mul_comm]
  refine (paired ((double_good v).series τ) ((double_good z).series τ)).congr_fun fun i => ?_
  rw [(transport ..).1,(transport ..).2,Complex.ofReal_add,add_mul,e_add,mul_mul_mul_comm]
  rfl

lemma cross_limit (hp : p ≠ 0) :
    let v := l.coord b f
    let z := w.val p
    let a := doubleFace v
    let c := doubleFace z
    let d := oddFace v
    InitialAt (fun τ => (l.block w τ v p).det)
      (a.low + c.low - 4*d.low)
      (a.initial * c.initial / d.initial^4) := by
  intro v z a c d
  have lead := (odd_good v).lead.sq.sq
  simp only [← pow_mul, show 2*2=4 from rfl, ← mul_assoc] at lead
  norm_num at lead
  simp only [block,ite_eq_right hp,raw_det]
  exact ((double_good v).lead.mul (double_good z).lead).div lead
    (pow_ne_zero _ (no_cancel (l.coord_not_mem b f)))

lemma flip_compare (u v : Plane ℝ)
    (h : (columnLeadingTerms u false).low ≤ (columnLeadingTerms v false).low) :
    (columnLeadingTerms v true).low ≤ (columnLeadingTerms u true).low := by
  have le : integerDistance (u true) ≤ integerDistance (v true) := by
    apply le_of_sq_le_sq _ (cuspD_nonneg _)
    simpa [columnLeadingTerms] using h
  simp [columnLeadingTerms,-one_div]
  exact pow_le_pow_left₀ (cuspD_nonneg _) (by rw [cuspD_flip,cuspD_flip]; gcongr) _

lemma opposite (hp : p ≠ 0) :
    let v := l.coord b f
    let r j := l.order b w f p j
    let x σ j := (rowFace v (w.val p) σ j).low - 2 * (oddFace v).low
    (∀ σ j, r j ≤ x σ j) ∧
    ∃ j, x false j = r j ∧ x true (!j) = r (!j) := by
  intro v r x
  have eq j : r j = min (x false j) (x true j) := by
    simp only [r,x,order,ite_eq_right hp,rowFace,oddFace,columnLeadingTerms,
      sign, Bool.false_eq_true, ↓reduceIte, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, one_mul, neg_mul,
      ← sub_eq_add_neg, siegelOrder_sq, min_sub_sub_right,v]
    ring
  have flip σ τ : x σ false ≤ x τ false → x τ true ≤ x σ true := by
    simpa [x,rowFace] using flip_compare _ _
  simp_rw [eq]
  refine ⟨?_, ?_⟩
  · rintro (_|_) j
    · exact min_le_left ..
    · exact min_le_right ..
  rcases le_total (x false false) (x true false) with h | h
  · exact ⟨false,(min_eq_left h).symm,(min_eq_right (flip _ _ h)).symm⟩
  · exact ⟨true,(min_eq_left (flip _ _ h)).symm,(min_eq_right h).symm⟩

lemma order_add (b w f) {p} (hp : p ≠ 0) :
    l.order b w f p false + l.order b w f p true =
    siegelOrder ((2:ℝ) • l.coord b f) + siegelOrder ((2:ℝ) • w.val p) -
      4 * siegelOrder (l.coord b f) := by
  let v := l.coord b f
  let z := w.val p
  let L j := l.order b w f p j + 2 * (oddFace v).low
  have left : IsLeast (range (crossDegree v z)) (L false + L true) := by
    obtain ⟨le,j,a,c⟩ := l.opposite b w f hp
    have le' σ i t : L i ≤ (rowFace v z σ i).degree t :=
      (le_sub_iff_add_le.mp (le σ i)).trans ((even_good ..).le t)
    have same i : L false + L true = L i + L (!i) := by cases i <;> simp [add_comm]
    constructor
    · obtain ⟨n,hn⟩ : (rowFace v z false j).low ∈ _ := (even_good ..).low.1
      obtain ⟨m,hm⟩ : (rowFace v z true (!j)).low ∈ _ := (even_good ..).low.1
      refine ⟨(j,n,m), ?_⟩
      rw [same j]
      exact congrArg₂ (· + ·) (hn.trans (sub_eq_iff_eq_add.mp a)) (hm.trans (sub_eq_iff_eq_add.mp c))
    · rintro _ ⟨⟨i,n,m⟩,rfl⟩
      rw [same i]
      exact add_le_add (le' false i n) (le' true (!i) m)
  change _ = (doubleFace v).low + (doubleFace z).low - 4 * (oddFace v).low
  rw [← left.unique (cross_low _ _)]
  dsimp only [L]
  ring

lemma columns (hp : p ≠ 0) : l.Columns b w f p where
  clear := by
    intro v z
    have h := l.clear_coord b f true
    have k := l.clear_half w hp true
    refine ⟨clear_s h, clear_s (clear_twice h),clear_s (clear_twice k),
      fun σ => l.clear_r ?_⟩
    cases σ
    · simpa [sign] using h.add k
    · simpa [sign,sub_eq_add_neg] using h.sub k
  determinant := by
    intro v z r a c d
    have e : r = a.low + c.low - 4*d.low := l.order_add b w f hp
    rw [e,sub_add_cancel]
    exact ⟨rfl,cross_low _ _,fun τ => l.cross_sum b w f τ hp,cross_initial _ _,
      no_cancel (l.double_not_mem b f),no_cancel (l.half_miss w hp),
      no_cancel (l.coord_not_mem b f),l.cross_limit b w f hp⟩
  opposite := l.opposite b w f hp

end Level

theorem columnFace_holds : ColumnFace where
  flip := cuspD_flip
  eta := eta_limit
  low := siegelOrder_sq
  odd := odd_good
  even := even_good
  no_cancel := no_cancel
  odd_term := odd_term
  even_term := even_term
  cancel v w := by rw [← e_add, ← e_zero]; congr 1; simp [sign,bracket]
  bij := half_bij
  transport := transport
  columns := Level.columns

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
