module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FFormal
public import OAI.NumberTheory.Transcendence.Arith.Lcm
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Binom

/-!
# Bounds for parallel systems

The key to the height calculation is to charge denominators using
`Arith.denom`, exploiting the fact that repeated integration divisions are
by *distinct* integers. We also give a local bound where we allow the
constants to grow faster with word length but gain on the dependence on
series index; this one will be used on the disk.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker
open PowerSeries

variable {K : Type} [Field K]

section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- Simultaneous bounds on adelic budget and individual loss (like `S.Fee` but
for any algebraic extension). -/
structure CapFee (f : Emb K → ℝ) (A : ℝ) : Prop where
  budget : Emb.Budget f A
  cap v : f v ≤ A

namespace CapFee

variable {A B : ℝ} {f g : Emb K → ℝ}

lemma mono (h : CapFee f A) (le : A ≤ B) : CapFee f B :=
  ⟨h.budget.mono le, fun v => (h.cap v).trans le⟩

lemma add (h : CapFee f A) (h' : CapFee g B) : CapFee (fun v => f v + g v) (A + B) :=
  ⟨h.budget.add h'.budget, fun v => add_le_add (h.cap v) (h'.cap v)⟩

lemma mul (h : CapFee f A) (hb : 0 ≤ B) : CapFee (fun v => B * f v) (B * A) :=
  ⟨h.budget.mul hb, fun v => mul_le_mul_of_nonneg_left (h.cap v) hb⟩

lemma arch (ha : 0 ≤ A) : CapFee (fun v : Emb K => v.arch A) A :=
  ⟨.arch ha, fun v => v.arch_le ha⟩

lemma of_budget (h : Emb.Budget f A) : ∃ B, CapFee f B := by
  obtain ⟨C,hC⟩ := h.light.bounded
  exact ⟨_, h.mono (le_max_left A C), fun v =>
    (le_abs_self _).trans ((hC v).trans (le_max_right ..))⟩

lemma logs {ι : Type*} {x : ι → K} (hx : (Set.range x).Finite)
    (hd : (jointDegree x : ℝ) ≤ B) (ha : affineHeight x ≤ A) :
    CapFee (fun v => v.logsAff x) (B * A) := by
  have hh := affineHeight_nonneg x
  have hb : 1 ≤ B := le_trans (by exact_mod_cast jointDegree_pos hx) hd
  refine ⟨(Emb.budget_logsAff hx).mono (ha.trans
    (le_mul_of_one_le_left (hh.trans ha) hb)), fun v => ?_⟩
  exact v.logsAff_le (mul_nonneg (by linarith) (hh.trans ha)) (fun i =>
    (v.abv_le_affineHeight hx i).trans (Real.exp_le_exp.mpr (mul_le_mul hd ha hh (by linarith))))

end CapFee

/-- Nonarch charge for dividing by n. -/
def toll (n : ℕ) (v : Emb K) : ℝ :=
  v.arch (log n) - log (v.abv n)

lemma bill_toll {n : ℕ} (hn : 0 < n) : CapFee (K := K) (toll n) (log n) := by
  refine ⟨(Emb.budget_arch (Real.log_natCast_nonneg n)).sub_log (y := (n:K)) (fun v => ?_), ?_⟩
  · simpa using v.abv_intCast_le (z := n) (a := log n)
      (by simpa using Real.le_exp_log (n : ℝ))
  intro v
  rw [toll, Emb.arch]
  split
  next hv =>
    have e : v.abv n = n := by simpa using v.abv_intCast_of_base hv n
    rw [e, sub_self]; exact Real.log_natCast_nonneg n
  have h := (abs_le.mp (v.abs_log_abv_le (↑(n : ℤ)))).1
  rw [height_intCast, ← jointDegree_const (ι := Unit),
    jointDegree_intCast K (fun _ => n)] at h
  simpa [max_eq_right (show (1:ℝ) ≤ n by exact_mod_cast hn)] using neg_le_neg h

omit [Algebra.IsAlgebraic ℚ K] in
lemma toll_mul (v : Emb K) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    toll (n*m) v = toll n v + toll m v := by
  rw [toll, toll, toll, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    Emb.arch_add, Nat.cast_mul, map_mul, Real.log_mul
    (v.abv.pos (by exact_mod_cast hn.ne')).ne'
    (v.abv.pos (by exact_mod_cast hm.ne')).ne']
  ring

lemma toll_mono (v : Emb K) {n m : ℕ} (h : n ∣ m) (hm : 0 < m) :
    toll n v ≤ toll m v := by
  obtain ⟨r,rfl⟩ := h
  have hn := Nat.pos_of_mul_pos_right hm
  have hr := Nat.pos_of_mul_pos_left hm
  rw [toll_mul v hn hr]
  exact le_add_of_nonneg_right ((bill_toll hr).budget.nonneg v)

/-- Charges indexed by upper bounds on order and word length. -/
structure Fees (v : Emb K) (f : ℕ → ℕ → ℝ) : Prop where
  nonneg n r : 0 ≤ f n r
  step {n m s r} : m < n → s < r → f m s + toll n v ≤ f n r
  mono {n m s r} : m ≤ n → s ≤ r → f m s ≤ f n r

lemma fees_sharp (v : Emb K) : Fees v (fun n r => toll (denom n r) v) where
  nonneg n r := (bill_toll (denom.pos n r)).budget.nonneg v
  step := by
    rintro (_|n) m s (_|r) hn hr <;> try omega
    rw [← toll_mul v (denom.pos ..) (by omega)]
    exact toll_mono v ((mul_dvd_mul (denom.dvd_mono (show m ≤ n by omega)
      (show s ≤ r by omega)) dvd_rfl).trans (PadicLogarithms.Torus.denom_succ_dvd ..)) (denom.pos ..)
  mono hm hs := toll_mono v (denom.dvd_mono hm hs) (denom.pos ..)

lemma fees_coarse (v : Emb K) : Fees v (fun n r => r * log (1+n)) where
  nonneg n r := mul_nonneg (by positivity) (Real.log_nonneg (by simp))
  step {n m s r} hn hr := by
    calc
      _ ≤ (s+1 : ℝ) * log (1+n) := by
        rw [add_mul, one_mul]
        have h : toll n v ≤ log n := (bill_toll (by omega)).cap v
        have : 0 < n := by omega
        apply add_le_add _ (h.trans _)
        · gcongr
        · gcongr; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (Real.log_nonneg (by simp))
  mono hm hs := by
    gcongr
    exact Real.log_nonneg (by simp)

end

variable {α : Type} {v : Emb K} {f : ℕ → ℕ → ℝ}

lemma Fees.word {ω : α → K⟦X⟧} (h : Fees v f) {c : ℝ}
    (hb : ∀ a i, v.abv (coeff i (ω a)) ≤ exp (((i:ℝ)+1)*c))
    (w : List α) (n : ℕ) :
    v.abv (coeff n (FormalHol.word ω w)) ≤ exp (n*c + f n w.length) := by
  induction w generalizing n with
  | nil =>
    rw [FormalHol.word, coeff_one]
    split
    · subst n; simpa using Real.one_le_exp (h.nonneg 0 0)
    · rw [map_zero]; positivity
  | cons a w ih =>
    rw [FormalHol.word, List.length_cons]
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, FormalHol.constantCoeff_prim, map_zero]
      positivity
    | succ n =>
      rw [FormalHol.coeff_succ_prim, ← Nat.cast_add_one, coeff_mul]
      set G := ((n+1:ℕ):ℝ) * c + f n w.length
      have est (p : ℕ × ℕ) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal n) :
          v.abv (coeff p.1 (ω a) * coeff p.2 (FormalHol.word ω w)) ≤ exp G := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        refine (v.abv_mul_le (hb a _) (ih _)).trans (Real.exp_le_exp.mpr ?_)
        dsimp only [G]
        subst n
        push_cast
        linarith [h.mono (show p.2 ≤ p.1+p.2 by omega) (le_refl w.length)]
      refine (v.abv_div_le (v.abv_sum_le est) _).trans (Real.exp_le_exp.mpr ?_)
      rw [Finset.Nat.card_antidiagonal]
      have := h.step (Nat.lt_succ_self n) (Nat.lt_succ_self w.length)
      unfold toll at this
      unfold G
      linarith

variable [Fintype α]

lemma card_word (α : Type) [Fintype α] (r : ℕ) :
    Fintype.card (Word α r) ≤ exp (r * (1 + (Fintype.card α : ℝ))) := by
  rw [Word.card, Nat.cast_sum]
  rw [mul_add, mul_one, Real.exp_add, Real.exp_nat_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))
  conv_rhs =>
    rw [← Nat.cast_add_one, ← Fintype.card_fin (r+1), ← Finset.card_univ,
      ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity)
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _).trans
    (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (Nat.le_of_lt_succ i.isLt))

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {r : ℕ}

/-- Local bound for the substituted letters, and a log-card bound for
the alphabet, word overhead and matrix dimension. -/
structure Size (M : α → Matrix I I k) (v : Emb k) (m d : ℝ) : Prop where
  nonneg : 0 ≤ m
  letters i j k : v.abv (M i j k) ≤ exp m
  alphabet : 1 + (Fintype.card α : ℝ) ≤ d
  dim : Fintype.card I ≤ exp d

namespace Size

variable {M : α → Matrix I I k} {m d : ℝ}

omit [DecidableEq I] in
lemma dual_size {v : Emb k} (h : Size M v m d) : Size (dual M) v m d :=
  ⟨h.nonneg, fun i j k => by simpa [dual] using h.letters i k j, h.alphabet, h.dim⟩

lemma prod {v : Emb k} (h : Size M v m d) (l : List α) (i j) :
    v.abv ((l.map M).prod i j) ≤ exp (l.length * (m + v.arch d)) := by
  induction l generalizing i with
  | nil => by_cases hi : i = j <;> simp [hi]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine (v.abv_sum_le_of_card h.dim (fun k _ =>
      v.abv_mul_le (h.letters a i k) (ih k))).trans (Real.exp_le_exp.mpr ?_)
    rw [List.length_cons, Nat.cast_add_one]
    exact le_of_eq (by ring)

lemma stencil {σ : k →+* K} (h : Size M (v.comap σ) m d)
    {u : Word α r → K} {b : ℝ} (hu : ∀ w, v.abv (u w) ≤ exp b) (i j) :
    v.abv (∑ w, u w * σ ((w.val.map M).prod i j)) ≤
      exp (b + r * (m + v.arch (2*d))) := by
  have hd : 0 ≤ d := (by positivity : (0:ℝ) ≤ 1 + Fintype.card α).trans h.alphabet
  rw [show b + _ = v.arch (r*d) + (b + r * (m + v.arch d)) by
    dsimp [Emb.arch]; split <;> ring]
  refine v.abv_sum_le_of_card ((card_word α r).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left h.alphabet (by positivity)))) (fun w _ => ?_)
  exact v.abv_mul_le (hu w) ((h.prod w.val i j).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr w.length_le)
      (add_nonneg h.nonneg (v.arch_nonneg hd)))))

end Size

namespace Stops

variable {l : Line k} {A : Cover l} {ω : α → Ω[A⁄k]}
  {M : α → Matrix I I k} {m d c : ℝ}
  {σ : k →+* K} {p : A.Pt σ}
  (h : Stops M r)
  (hs : Size M (v.comap σ) m d)
  (hb : ∀ a i, v.abv (coeff i (A.taylor p (A.ω.symm (ω a)))) ≤ exp (((i:ℝ)+1)*c))
  (hf : Fees v f)

include hs hb hf

lemma fore_bound (n : ℕ) (i j) :
    v.abv (coeff n (h.fore ω p i j)) ≤ exp (n*c + f n r + r * (m + v.arch (2*d))) := by
  rw [fore, subst_apply, Matrix.sum_apply, map_sum]
  simp only [Matrix.smul_apply, map_apply, RingHom.comp_apply, smul_eq_mul, coeff_mul_C]
  refine hs.stencil (fun w => ?_) i j
  rw [Cover.holSeries, FormalHol.frame_apply _ _ w.length_le]
  exact (hf.word hb w.val n).trans (Real.exp_le_exp.mpr
    (add_le_add le_rfl (hf.mono le_rfl w.length_le)))

lemma back_bound (n : ℕ) (i j) :
    v.abv (coeff n (h.back ω p i j)) ≤ exp (n*c + f n r + r * (m + v.arch (2*d))) :=
  h.dual_stops.fore_bound hs.dual_size hb hf n j i

end Stops

lemma CapFee.number [NumberField k] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {ι : Type*} {x : ι → k} (hx : (Set.range x).Finite) {h : ℝ}
    (hd : (Module.finrank ℚ k : ℝ) ≤ h) (ha : affineHeight x ≤ h) (σ : k →+* K) :
    ∃ f, CapFee f (h^2) ∧ ∀ (v : Emb K) i, v.abv (σ (x i)) ≤ exp (f v) := by
  have hy := finiteRange_map hx σ
  rw [sq]
  refine ⟨_, .logs hy ?_ ?_, fun v => v.abv_le_exp_logsAff hy⟩
  · rw [jointDegree_map σ x]; exact (Nat.cast_le.mpr (jointDegree_le x)).trans hd
  · rwa [affineHeight_map σ x]

namespace Allowed

variable [NumberField k] {D : Type} {h : ℝ}
  {M : α → Matrix I I k}

omit [Fintype α] in
lemma dim' (t : Allowed D M r h) : Nat.card (D × I) ≤ exp h :=
  (Real.le_exp_log _).trans (Real.exp_le_exp.mpr t.dim)

variable [Finite D] [Nonempty D]

omit [Fintype α] in
lemma dimI (t : Allowed D M r h) : Fintype.card I ≤ exp h := by
  refine le_trans ?_ t.dim'
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := I)]
  exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ Nat.card_pos)

lemma bill (t : Allowed D M r h) (hd : (Module.finrank ℚ k : ℝ) ≤ h)
    (ha : 1 + (Fintype.card α : ℝ) ≤ h) [CharZero K] [Algebra.IsAlgebraic ℚ K] (σ : k →+* K) :
    ∃ f, CapFee f (h^2) ∧ ∀ v, Size M (v.comap σ) (f v) h := by
  obtain ⟨f,hf,b⟩ := CapFee.number (Set.finite_range _) hd t.size σ
  exact ⟨f,hf,fun v => ⟨hf.budget.nonneg v, fun i j k => b v (i,j,k), ha, t.dimI⟩⟩

lemma letterSize (t : Allowed D M r h) (hd : (Module.finrank ℚ k : ℝ) ≤ h)
    (ha : 1 + (Fintype.card α : ℝ) ≤ h) (v : Emb k) :
    Size M v (h^2) h := by
  obtain ⟨f,hf,b⟩ := t.bill hd ha (RingHom.id k)
  exact ⟨by positivity, fun i j k => ((b v).letters i j k).trans
    (Real.exp_le_exp.mpr (hf.cap v)), ha, t.dimI⟩

end Allowed

end OAI.NumberTheory.Transcendence.Exponential.RR.F
