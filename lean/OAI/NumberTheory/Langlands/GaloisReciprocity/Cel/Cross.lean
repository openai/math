module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mode.Echo
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corr
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Energy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelDefs
public import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Prime cross term
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace

variable {L : Lab}


namespace Score

open Langlands

def Low (F : Score L) (s : Set ℝ) : Prop :=
  ∀ x, F x ≠ 0 → x.1.toAdd ∈ s

lemma low (F : Score L) : ∃ b : ℝ, Low F (Icc (-b) b) := by
  obtain ⟨b,h⟩ := (F.signal.hasCompactSupport.image
    (continuous_fst.toAdd.abs)).bddAbove
  exact ⟨b,fun x hx => abs_le.mp (h ⟨_,subset_tsupport _ hx,rfl⟩)⟩

end Score

/-- Correlation via a compact pair law. -/
def bump (μ : Pair L) (s : ℝ) (F G : Score L) : ℂ :=
  ∫ x : ℝ, ∫ p, conj (F (ofAdd x,p.1)) * G (ofAdd (x+s),p.2) ∂μ

lemma bump_signal (s : ℝ) (F G : Score L) :
    IsSignal (fun w : ℝ × (L.G × L.G) =>
      conj (F (ofAdd w.1,w.2.1)) * G (ofAdd (w.1+s),w.2.2)) := by
  apply bounds_mul
  · exact remask (X := Beat) (Y := L.G × L.G) (star F).signal (p := fun z => z.2.1)
      (by fun_prop)
  · fun_prop
  · exact G.signal.bdd.imp fun _ h _ => h _

lemma bump_integrable (μ : Pair L) [IsFiniteMeasure μ] (s) (F G : Score L) :
    Integrable (fun x : ℝ => ∫ p, conj (F (ofAdd x,p.1)) * G (ofAdd (x+s),p.2) ∂μ) :=
  (bump_signal s F G).integrable.integral_prod_left

lemma bump_out {F G : Score L} {a b} (hf : Low F (Icc (-a) a))
    (hg : Low G (Icc (-b) b)) {s} (h : a+b < |s|) (μ : Pair L) :
    bump μ s F G = 0 := by
  have e (x : ℝ) (u v : L.G) : conj (F (ofAdd x,u)) * G (ofAdd (x+s),v) = 0 := by
    by_cases hu : F (ofAdd x,u) = 0
    · simp [hu]
    by_cases hv : G (ofAdd (x+s),v) = 0
    · rw [hv,mul_zero]
    have h₁ : |x| ≤ a := abs_le.mpr (hf _ hu)
    have h₂ : |x+s| ≤ b := abs_le.mpr (hg _ hv)
    exact (h.not_ge (by
      rw [show s = (x+s)-x by ring]
      linarith [abs_sub (x+s) x])).elim
  simp only [bump,e,integral_zero]

lemma bump_join (μ : Pair L) [IsFiniteMeasure μ] (s) (F G H : Score L) :
    bump μ s F (G+H) = bump μ s F G + bump μ s F H := by
  unfold bump
  simp_rw [Reading.coe_add, Pi.add_apply, mul_add]
  have hi (g : Score L) (x) := (Frame.both_signal (slice (ofAdd x) F)
    (slice (ofAdd (x+s)) g)).integrable (μ := μ)
  simp only [slice_apply] at hi
  simp_rw [integral_add (hi G _) (hi H _)]
  exact integral_add (bump_integrable ..) (bump_integrable ..)

lemma bump_smul (μ : Pair L) (s c) (F G : Score L) :
    bump μ s F (c • G) = c * bump μ s F G := by
  simp [bump,mul_left_comm _ c,integral_const_mul]

lemma bump_both_star (μ : Pair L) (s) (F G : Score L) :
    bump μ s (star F) (star G) = conj (bump μ s F G) := by
  simp [bump,← integral_conj]

lemma bump_star (μ : Pair L) (s) (F G : Score L) :
    conj (bump μ s F G) = bump (μ.map Prod.swap) (-s) G F := by
  unfold bump
  conv => rhs; rw [← integral_add_right_eq_self _ s]
  rw [← integral_conj]
  congr 1; funext x
  rw [integral_map measurable_swap.aemeasurable, ← integral_conj]
  · simp [mul_comm]
  · exact (Frame.both_signal (slice (ofAdd (x+s)) G)
      (slice (ofAdd _) F)).measurable.aestronglyMeasurable

lemma bump_shift (μ : Pair L) (s) (F G : Score L) (t) :
    bump μ s (shift t F) (shift t G) = bump μ s F G := by
  unfold bump
  rw [← integral_add_left_eq_self _ t]
  simp [shift_apply,jump,mul_assoc]

lemma Mode.bump_cut {μ : Pair L} (hμ : Coupled μ) (i : Mode L)
    (s) (F G : Score L) :
    bump (drift μ) s F (i.cut G) = i.coeff μ * tune F (i.cut G) s := by
  rw [tune_eq, ← integral_const_mul]
  unfold bump
  congr 1; funext x
  exact i.echo (slice (ofAdd x) F) (slice (ofAdd (x+s)) (i.cut G)) hμ (by simp [i.slice_cut])

def lapPair (z : ℝ) (F G : Score L) : ℂ :=
  conj (mean (twist (-z) F)) * mean (twist z G)

lemma lapPair_star (z) (F G : Score L) :
    conj (lapPair z F G) = lapPair (-z) G F := by simp [lapPair,mul_comm]

lemma lapPair_shift (z) (F G : Score L) (s) :
    lapPair z (shift s F) (shift s G) = lapPair z F G := by
  unfold lapPair
  simp_rw [← mean_total (twist _ _)]
  simp only [twist_shift,map_smul,total_shift]
  simp only [smul_eq_mul,map_mul,← Complex.exp_conj,map_neg,Complex.conj_ofReal]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  simp

lemma Mode.mean_facet (i : Mode L) (f : Frame L) :
    mean (i.facet f) = i.offset * mean f := by
  simp [facet_def,mean_mul,mean_e,mul_comm]

lemma mean_inner (f : Frame L) :
    ⟪f,Frame.white L⟫_ℂ = conj (mean f) := by
  simp [Frame.inner_def,integral_conj,Frame.mean_def]

lemma Mode.lap_cut (i : Mode L) (z) (F G : Score L) :
    lapPair z F (i.cut G) = i.offset * laplace (tune F (i.cut G)) z := by
  rw [lapPair,laplace_tune,Complex.conj_ofReal,
    ← mean_total, ← mean_total (twist _ (i.cut G)), ← i.cut_twist,i.total_cut,i.mean_facet]
  cases i with
  | scalar =>
    rw [facet_def,e,Frame.mul_white,inner_smul_right,mean_inner]
    simp only [offset,Complex.ofReal_one, one_mul]
    rw [mul_comm]
  | blank | wave => simp [offset]

/-- Input packet for cell analytics. -/
structure Oxide (L : Lab) where
  E : (TimeGroup L.G → ℝ) → ℝ≥0∞
  S : Set Nat.Primes
  Λ : Quarters → Pair L
  laws : IsEnergy E
  finite : S.Finite
  mixed : Mixed L.label E S Λ

namespace Oxide

variable (s : Oxide L)

lemma joint (q) : Coupled (s.Λ q) := ⟨s.mixed.left q, s.mixed.right q⟩

def needle (q : Quarters) (F G : Score L) : ℂ :=
  if q.1 ∈ s.S then 0 else primeWeight q *
    (bump (drift (s.Λ q)) (primeTime q) F G +
     conj (bump (drift (s.Λ q)) (primeTime q) G F))

variable (F G : Score L)

def cross : ℂ :=
  (lapPair (1/2) F G + conj (lapPair (1/2) G F)) - ∑' q, s.needle q F G

lemma needle_finite : (support (fun q => s.needle q F G)).Finite := by
  obtain ⟨a,ha⟩ := low F
  obtain ⟨b,hb⟩ := low G
  apply (finite_primeTime_le (a+b)).subset
  intro q h
  by_contra! e
  have e' : a+b < |primeTime q| := lt_of_lt_of_le (not_le.mp e) (le_abs_self _)
  exact h (by simp [needle,bump_out ha hb e',bump_out hb ha (s := primeTime q) (by linarith)])

lemma summable_needle : Summable (fun q => s.needle q F G) :=
  summable_of_hasFiniteSupport (s.needle_finite ..)

lemma cross_swap : conj (s.cross F G) = s.cross G F := by
  have he (q) : conj (s.needle q F G) = s.needle q G F := by
    unfold needle
    split <;> simp
    exact .inl (add_comm _ _)
  rw [cross,cross,map_sub,map_add]
  simp_rw [Complex.conj_tsum, he]
  rw [starRingEnd_self_apply,add_comm]

lemma cross_shift (t) : s.cross (shift t F) (shift t G) = s.cross F G := by
  simp [cross,needle,lapPair_shift,bump_shift]

lemma cross_add (H) : s.cross F (G+H) = s.cross F G + s.cross F H := by
  have he (q) : s.needle q F (G+H) = s.needle q F G + s.needle q F H := by
    have := (s.joint q).drifted.prob
    simp only [needle,bump_star]
    split
    · rw [add_zero]
    · rw [bump_join,bump_join,add_add_add_comm,mul_add]
  simp only [cross, lapPair_star]
  simp only [lapPair,map_add,mul_add,he, (s.summable_needle ..).tsum_add
    (s.summable_needle ..)]
  rw [add_add_add_comm, add_sub_add_comm]

lemma cross_smul (c : ℂ) : s.cross F (c • G) = c * s.cross F G := by
  have he (q) : s.needle q F (c • G) = c * s.needle q F G := by
    simp only [needle,bump_star]
    split
    · rw [mul_zero]
    · rw [bump_smul,bump_smul, ← mul_add,mul_left_comm]
  have hp (z) : lapPair z F (c • G) = c * lapPair z F G := by
    rw [lapPair, lapPair,map_smul,map_smul, smul_eq_mul,mul_left_comm]
  simp only [cross, lapPair_star, hp,he,tsum_mul_left]
  rw [mul_sub,mul_add]

def right : Score L →ₗ[ℂ] ℂ where
  toFun := s.cross F
  map_add' := s.cross_add F
  map_smul' c x := s.cross_smul F x c

lemma cross_sum {α : Type*} (U : Finset α) (V : α → Score L) :
    s.cross F (∑ i ∈ U, V i) = ∑ i ∈ U, s.cross F (V i) := map_sum (s.right F) V U

private lemma both_lap :
    pole (tune F G) =
      laplace (tune F G) ↑((1/2 : ℝ)) + laplace (tune F G) ↑((-(1/2) : ℝ)) := by
  have hi (z : ℂ) : Integrable (fun x : ℝ => Complex.exp (z*x) • tune F G x) :=
    ((tune_signal F G).continuous_mul (g := fun x : ℝ => Complex.exp (z*x)) (by fun_prop)).integrable
  rw [pole, laplace,laplace, ← integral_add (hi _) (hi _)]
  congr 1; funext x
  simp only [Complex.ofReal_add, Complex.ofReal_exp,smul_eq_mul, add_mul]
  push_cast
  ring_nf

/-- Positive-frequency orientation and normalization. -/
theorem tune_kernel (i : Mode L) :
    s.cross F (i.cut G) =
      timeKernel s.S i.offset (fun q => i.coeff (s.Λ q)) (tune F (i.cut G)) := by
  rw [cross,timeKernel,both_lap,mul_add,lapPair_star,i.lap_cut,i.lap_cut]
  congr 1
  apply tsum_congr; intro q
  have := (s.joint q).prob
  rw [needle, i.bump_cut (s.joint q), bump_star, ← drift_swap,
    i.bump_cut (s.joint q).swap, i.coeff_swap (s.joint q)]

end Oxide

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
