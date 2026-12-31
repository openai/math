module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Bounds
public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Normalization
import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.BinarySimple
import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.PureElement
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.SymmetricPower.Binary

/-!
# The binary case (Z:symmetric)

The determinant condition plus Frobenius purity gives weight one. As in the
paper, multiplication of eigenvalues gives the weight of the symmetric powers
and the Chebyshev formula for traces.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

open Module LAG Filter

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] [PeriodRings]
  (ι : QpBar p ≃+* ℂ) {D : FRep (QpBar p) (AbsGal F)}

lemma good (hg : D.Geometric) : ∀ᶠ v in cofinite, D.Good v := by
  filter_upwards [commonGood_cofinite (fun _ : Unit => hg)] with v hv
  exact ⟨hv.1, hv.2 ()⟩

namespace Binary

lemma simple_sym (h : Binary D) (n : ℕ) : (D.sym n).Simple :=
  simple_sym_dense D h.dim h.dense n

lemma simple (h : Binary D) : D.Simple :=
  (sym_one D).simple.mp (h.simple_sym 1)

lemma dim_sym (h : Binary D) (n : ℕ) : (D.sym n).dim = n+1 := by
  rw [FRep.dim_sym, h.dim, Nat.multichoose_two]

lemma strong (h : Binary D) (n : ℕ) (H : Subgroup (AbsGal F))
    (ho : IsOpen (H : Set (AbsGal F))) : ((D.sym n).comp H.subtype).Simple := by
  have : H.FiniteIndex := by
    have := H.quotient_finite_of_isOpen ho
    exact ⟨Nat.card_pos.ne'⟩
  exact simple_sym_dense (D.comp H.subtype) h.dim (zDense_linear_restrict _ h.dense H) n

lemma galRes [GeoAPI] (h : Binary D) {L : Type} [Field L] [NumberField L]
    (f : ClosureHom F L) : Binary (D.galRes f) where
  geometric := h.geometric.galRes _
  dim := h.dim
  det := by
    ext g
    change D.det (f.galMap g) = _
    rw [h.det, cycloPow, cycloPowOver_galMap]
  dense := by
    apply (zDense_linear_restrict _ h.dense f.range).mono
    rintro _ ⟨⟨_, g, rfl⟩, rfl⟩
    exact ⟨g, Units.ext rfl⟩

lemma geometric_sym [GeoAPI] (h : Binary D) (n : ℕ) : (D.sym n).Geometric := by
  suffices (D.tensorPower n).Geometric from this.of_subquotient (sym_subquotient D n)
  induction n with
  | zero => exact D.tensorPower_zero.geometric_iff.mpr FRep.geometric_one
  | succ n ih => exact (tensorPower_succ D n).geometric_iff.mpr (ih.tensor h.geometric)

omit [PeriodRings] in
lemma mat_diag {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V]
    {f : Module.End k V} {n : ℕ} (b : Basis (Fin n) k V) (a : Fin n → k)
    (hf : ∀ i, f (b i) = a i • b i) :
    LinearMap.toMatrix b b f = Matrix.diagonal a := by
  ext i j
  by_cases h : i = j <;> simp [LinearMap.toMatrix_apply, hf, h]

/-- The two eigenvalues and explicit traces on all symmetric powers. -/
structure Roots (D : FRep (QpBar p) (AbsGal F)) (w : ℤ) (v : FinPlace F) where
  z : ℂ
  y : ℂ
  norm_z : ‖z‖ = (v.q : ℝ) ^ ((w : ℝ)/2)
  norm_y : ‖y‖ = (v.q : ℝ) ^ ((w : ℝ)/2)
  prod : z * y = v.q
  sum : ι (D.aFrobTrace v) = z + y
  traces (n : ℕ) :
    ι ((D.sym n).aFrobTrace v) = ∑ i ∈ Finset.range (n+1), z ^ i * y ^ (n-i)

open _root_.SymmetricPower SymmetricPower in
lemma roots (h : Binary D) (w : ℤ) (v : FinPlace F) (hv : D.Good v)
    (hf : FrobInfo ι D w v) : Nonempty (Roots ι D w v) := by
  obtain ⟨b, a, ha, hr⟩ := eigenbasis D v.aFrob hf.ss h.dim
  let r (i) := (a i).val
  have hm := mat_diag b r ha
  refine ⟨ι (r 1), ι (r 0), hf.norm _ (hr 1), hf.norm _ (hr 0), ?_, ?_, fun n => ?_⟩
  · have : D.det v.aFrob = r 0 * r 1 := by
      change LinearMap.det _ = _
      rw [← LinearMap.det_toMatrix b, hm, Matrix.det_diagonal, Fin.prod_univ_two]
    rw [mul_comm, ← map_mul, ← this, h.det, cycloPow, v.cycloPowOver_aFrob hv.1]
    simp
  · change ι (LinearMap.trace _ _ _) = _
    rw [LinearMap.trace_eq_matrix_trace _ b, hm, Matrix.trace_diagonal, Fin.sum_univ_two,
      map_add, add_comm]
  · change ι (LinearMap.trace _ _ (map (Fin n) (D.ρ v.aFrob))) = _
    rw [LinearMap.trace_eq_matrix_trace _ (binaryBasis b n),
        mat_diag _ _ (map_binaryBasis_of_diagonal b b _ r ha),
        Matrix.trace_diagonal, map_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, map_pow, map_pow, mul_comm]

variable {ι}

omit [PeriodRings] in
lemma Roots.weight {w : ℤ} {v : FinPlace F} (r : Roots ι D w v) : w = 1 := by
  have hq : 1 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
  have eq := congrArg norm r.prod
  rw [norm_mul, r.norm_z, r.norm_y, ← Real.rpow_add (zero_lt_one.trans hq),
      add_halves, Complex.norm_natCast] at eq
  have : (w : ℝ) = 1 := by
    apply (Real.strictMono_rpow_of_base_gt_one hq).injective
    dsimp only
    rw [eq, Real.rpow_one]
  exact_mod_cast this

omit [PeriodRings] in
lemma Roots.cheby {v : FinPlace F} (r : Roots ι D 1 v) (n : ℕ) :
    (U n (x ι D v)).im = 0 ∧
    ‖U n (x ι D v)‖ ≤ n + 1 ∧
    U n (x ι D v) = ((v.q : ℝ) ^ (-(n : ℝ) / 2)) • ι ((D.sym n).aFrobTrace v) := by
  have hq : 0 < (v.q : ℝ) := by exact_mod_cast zero_lt_one.trans v.one_lt_q
  let a : ℝ := (v.q : ℝ) ^ ((-1 : ℝ) / 2)
  have ha : 0 < a := Real.rpow_pos_of_pos hq _
  let z : ℂ := a * r.z
  let y : ℂ := a * r.y
  have hp : z * y = 1 := by
    rw [show z * y = ↑a * ↑a * (r.z * r.y) from mul_mul_mul_comm .., r.prod]
    have : a * a * v.q = 1 := by
      rw [show a * a = (v.q : ℝ) ^ (-1 : ℝ) from by rw [← Real.rpow_add hq, add_halves],
        Real.rpow_neg_one, inv_mul_cancel₀ hq.ne']
    exact_mod_cast this
  have hz : ‖z‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, r.norm_z,
      ← Real.rpow_add hq]
    norm_num
  have hy : ‖y‖ = 1 := by simpa [hz] using congrArg norm hp
  have hx : x ι D v = ↑a * (r.z + r.y) := by rw [x, r.sum]; rfl
  have hx' : x ι D v = z + y := by rw [hx, mul_add]
  refine ⟨?_, ?_, ?_⟩
  · have hzy : y = (starRingEnd ℂ) z := by
      apply mul_left_cancel₀ (show z ≠ 0 by simp [← norm_ne_zero_iff, hz])
      rw [hp, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      simp
    rw [hx', hzy, Complex.add_conj]
    change (U n (Complex.ofRealHom (2*z.re))).im = _
    rw [← map_U]
    rfl
  · rw [hx', U_geo hp]
    exact (norm_sum_le _ _).trans (by simp [hz, hy])
  · rw [hx, U_scaled (x := r.z) hp, r.traces, Complex.real_smul,
        show (v.q : ℝ) ^ (-(n : ℝ) / 2) = a ^ n from by
          rw [← Real.rpow_mul_natCast hq.le]
          ring_nf, Complex.ofReal_pow]

variable (ι) [BlockPurity]

include ι in
lemma floor (h : Binary D) : ⌊D.arithWeight⌋ = 1 := by
  obtain ⟨v,hv⟩ := (good h.geometric).exists
  obtain ⟨r⟩ := h.roots ι _ v hv ((BlockPurity.simple ι h.geometric h.simple).2 v hv)
  exact r.weight

include ι in
lemma arith (h : Binary D) : D.arithWeight = 1 := by
  rw [(BlockPurity.simple ι h.geometric h.simple).1, h.floor ι, Int.cast_one]

lemma info (h : Binary D) (v : FinPlace F) (hv : D.Good v) : FrobInfo ι D 1 v := by
  rw [← h.floor ι]
  exact (BlockPurity.simple ι h.geometric h.simple).2 v hv

lemma weight (h : Binary D) (n : ℕ) : (D.sym n).HasWeight ι (-n) := by
  have hw := hasWeight_of_info ((good h.geometric).mono (h.info ι))
  suffices (D.tensorPower n).HasWeight ι (-n) from this.of_isSubquotient (sym_subquotient D n)
  induction n with
  | zero =>
    rw [D.tensorPower_zero.hasWeight_iff, Nat.cast_zero, neg_zero]
    exact FRep.hasWeight_one
  | succ n ih =>
    rw [(tensorPower_succ D n).hasWeight_iff, Nat.cast_succ, neg_add]
    exact ih.tensor hw

lemma roots_one (h : Binary D) (v : FinPlace F) (hv : D.Good v) :
    Nonempty (Roots ι D 1 v) :=
  h.roots ι 1 v hv (h.info ι v hv)

variable [GeoAPI]

include ι in
lemma arith_sym (h : Binary D) (n : ℕ) : (D.sym n).arithWeight = n := by
  rw [(pure_of_weight (h.simple_sym n) (h.geometric_sym n) (h.weight ι n)).1, Int.cast_natCast]

lemma powerData (h : Binary D) : PowerData ι D where
  good := good h.geometric
  simple := h.simple_sym
  strong := h.strong
  dim := h.dim_sym
  geometric := h.geometric_sym
  weight := h.weight ι
  real n v hv := ((h.roots_one ι v hv).some.cheby n).1
  trace n v hv := ((h.roots_one ι v hv).some.cheby n).2.2

end Binary

variable [BlockPurity] [GeoAPI]

public theorem prove_symmetricBasics : SymmetricBasics := by
  intro E _ _ l _ σ X h
  refine ⟨fun f => h.galRes f, h.arith σ, good h.geometric,
    fun n => ⟨h.simple_sym n, h.dim_sym n, h.geometric_sym n,
      h.arith_sym σ n, fun v hv => (h.roots_one σ v hv).some.cheby n⟩⟩

public theorem prove_symmetricMoment [FiniteInputs] [FrequencyAssumption] : SymmetricMoment := by
  intro E _ _ l _ σ X h s hs
  exact ⟨(h.powerData σ).dyadic s hs, (h.powerData σ).moment s hs⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
