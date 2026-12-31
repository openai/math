module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Front
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Tape
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.PulseDetect

/-!
# Winding tapes into circuits; speaker

Vertical label spool is a Frobenius-power sequence; read as arithmetic rows
obeying the recurrence. Then the moment peak detects the forbidden pulse,
unless the exponent is the log of a root product.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open ArithmeticGeometry.Langlands

set_option autoImplicit false

open Filter Word _root_.NumberField Polynomial

variable {K : Type} [NontriviallyNormedField K]
    {R : Rows (AbsGal ℚ) K} {v : FinPlace ℚ}
    {n d r m : ℕ} {s : Shift d r} {q : Polynomial ℤ}

/-- Row relation, including conjugated shifts. -/
lemma combo (kill : aeval (R.act v.aFrob) q = 0)
    (sh : s.Compatible q) {ψ} (conj : IsConj v.aFrob ψ)
    (g) (j : Fin (d+1)) :
    R.row (ψ^j.val * g) = ∑ k, s.a j k • R.row (ψ^k.val * g) := by
  obtain ⟨b,eq⟩ := sh j
  have e := congrArg (aeval (R.act v.aFrob)) eq
  rw [map_mul, kill, zero_mul, map_sub, sub_eq_zero] at e
  simp only [map_sum, map_zsmul, map_pow, aeval_X] at e
  obtain ⟨a,rfl⟩ := isConj_iff.mp conj
  have h (i : ℕ) :
      R.row ((a * v.aFrob * a⁻¹)^i * g) =
        R.act a ((R.act v.aFrob ^ i) (R.row (a⁻¹ * g))) := by
    rw [conj_pow, ← map_pow, R.act_row, R.act_row]
    simp [mul_assoc]
  simp_rw [h]
  rw [e, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, map_zsmul]

variable [LocalFld K] [IsUltrametricDist K]

lemma spools (kill : aeval (R.act v.aFrob) q = 0)
    (sh : s.Compatible q)
    {V : BandID n d → Type} {label : Sigma V → AbsGal ℚ}
    {i} {x} (run : spool R v m label i x) :
    tracks s (fun z => redVec m (R.row (label z))) i x := by
  obtain ⟨g,ψ,conj,hrow⟩ := run
  refine ⟨fun k => redVec m (R.row (ψ^k.val*g)), fun j => (hrow j).row.trans ?_⟩
  rw [combo kill sh conj]
  apply RedVec.eq
  intro k
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Red.sum (fun i _ => ?_)
  rw [Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
  exact Red.mul ⟨s.a j i, by simp, by simp⟩ (R.row_red _ k)

variable {E : Type} [Field E] [NumberField E]
    {c : Codec E K} {t : Nat.Primes → 𝓞 E} {D : K}

lemma chip (h : ‖D‖ ≤ 1) (g b) (p : Nat.Primes)
    (step : tick R
      (fun p => c.emb (t p) = D * R.coeff (FinPlace.ratEquiv.symm p).aFrob) m g b p) :
    redVec m (R.row g) ⬝ᵥ (red m D • redVec m (R.col b)) = c.red m (t p) := by
  obtain ⟨trace,ψ,hψ,eq⟩ := step
  obtain ⟨a,rfl⟩ := isConj_iff.mp hψ
  rw [eq.row, dotProduct_smul, R.dot_red, mul_inv_cancel_right,
    smul_eq_mul, ← red_mul h (R.norm_coeff_le _),
    mul_assoc a, R.coeff_comm a, inv_mul_cancel_right, ← trace]
  exact red_val (c.int (t p))

lemma wind (h : ‖D‖ ≤ 1)
    (tapes : Tapes R v (fun p => c.emb (t p) = D * R.coeff (FinPlace.ratEquiv.symm p).aFrob))
    (kill : aeval (R.act v.aFrob) q = 0) :
    Circuits c t R.ι (Real.log v.q) q := by
  intro d r s sh n hn ε δ M he hd hm
  filter_upwards [tapes n d hn ε δ M he hd hm] with T hT req
  obtain ⟨C,abc,mc,Y,V,fv,chart,label,ok,norm,vert,polls⟩ := hT req
  let m := precision M T
  refine ⟨C,abc,mc,Y,V,fv,chart,fun z => redVec m (R.row (label z)),ok,norm,?_,?_⟩
  · intro i
    obtain ⟨h',g,c',L,fl,S,f,a,b,d',e⟩ := vert i
    exact ⟨h',g,c',L,fl,S,f,a,b,fun t => spools kill sh (d' t),e⟩
  · intro i
    obtain ⟨J,fj,wt,mark,store,η,a,b,edges,endpt⟩ := polls i
    refine ⟨J,fj,wt,mark,fun y => red m D • redVec m (R.col (store y)),η,a,b,?_,endpt⟩
    intro x y nz
    obtain ⟨edge,max⟩ := edges x y nz
    exact ⟨chip h _ _ _ edge,max⟩

open PNT Real

lemma mass_rat (w : FinPlace ℚ → ℝ) {s : Set ℝ} (hs : BddAbove s) :
    primes.mass (w ∘ FinPlace.ratEquiv.symm) s = (ideals ℚ).mass w s := by
  refine Finset.sum_equiv FinPlace.ratEquiv.symm ?_ ?_
  · intro p
    rw [primes.mem_window hs, (ideals ℚ).mem_window hs, primes_L,
      ideals_L, FinPlace.q_rat, FinPlace.p_ratEquiv_symm]
  · intro p _
    rw [primes_L, primes_q, ideals_L, ideals_q, FinPlace.q_rat, FinPlace.p_ratEquiv_symm]
    rfl

lemma pow_eq (v : FinPlace ℚ) (b : ℝ) :
    (v.q : ℝ) ^ b = exp (b * log v.q) := by
  rw [rpow_def_of_pos (show (0:ℝ) < v.q from (ideals ℚ).pos v), mul_comm]

lemma pow_rat (p : Nat.Primes) (b : ℝ) :
    ((FinPlace.ratEquiv.symm p).q : ℝ) ^ b = exp (b * primes.L p) := by
  rw [pow_eq, FinPlace.q_rat, FinPlace.p_ratEquiv_symm]
  rfl

public theorem speaker [SharpPrimeTheorem] (pulse : PulseTheorem) (tape : TapeTheorem) :
    Speaker := by
  rintro K _ _ _ R fin E _ _ _ c t σ β ⟨b, gr⟩ g ⟨D,h,hD⟩ v hv q mq kill
  let u := t ∘ FinPlace.ratEquiv.symm
  have go : Tendsto FinPlace.ratEquiv.symm cofinite cofinite :=
    FinPlace.ratEquiv.symm.injective.tendsto_cofinite
  simp_rw [pow_eq v β]
  refine recurrence (c := c) (σ := σ) (I := R.ι) (t := u) pulse
    (L := log v.q) (β := β) ?_ ?_ ?_ mq ?_
  · exact log_le_log (by norm_num) (by exact_mod_cast (ideals ℚ).two_le v)
  · refine ⟨b, ?_⟩
    filter_upwards [go.eventually gr] with p gp
    rwa [← pow_rat]
  · refine ⟨fun p => sq_nonneg _, fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [go.eventually (g.upper _ ha)] with p gp
      rwa [← pow_rat]
    · exact (g.lower _ ha).mono fun T ht =>
        ht.trans_eq (mass_rat _ bddAbove_Icc).symm
  · exact wind h (tape R fin _ (go.eventually hD) v hv) kill

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
