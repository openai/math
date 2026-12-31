module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Broadcast
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.Tower
import OAI.NumberTheory.Langlands.RowsFrame
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Frame with a second character

Simultaneous independence for the trace columns and a finite run of cyclotomic powers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open _root_.NumberField _root_.Filter Incidence.Packets Real
open scoped ContDiff

local notation "G" => AbsGal ℚ
variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable {p : ℕ} [Fact p.Prime] {f : G → QpBar p} {ι : AlgClosure ℚ →+* QpBar p} {E₀ : LField}
  (d : Desk f ι E₀)

structure Second where
  u : G →* d.K
  norm (g) : ‖u g‖ = 1
  eq (g j) : d.j ((u g) ^ (j : ℕ)) = cycloPow ℚ p j g
  continuous : Continuous u
  quiet : ∀ᶠ q : FinPlace ℚ in cofinite, ∀ i ∈ AbsGal.inertia q.Comp, u (q.loc.galMap i) = 1
  frob : ∀ᶠ q : FinPlace ℚ in cofinite, u q.aFrob = q.q
  sep : ∃ g, Function.Injective fun j : ℕ => cycloPow ℚ p j g

namespace Second

open ArithmeticGeometry.Langlands

variable {d}
variable (s : Second d)

def chi (k : ℕ) (g : G) (j : Fin k) : d.K := s.u g⁻¹ ^ j.val

def belt (k : ℕ) (g : G) : d.R.ι ⊕ Fin k → d.K := Sum.elim (d.R.col g) (s.chi k g)

include s in
lemma independent (hc : ClearSky f) (k : ℕ) :
    LinearIndependent (QpBar p)
      (fun j : Fin k => (translateSpan f).mkQ (cycloPow ℚ p j.val)) := by
  let M := translateSpan f
  obtain ⟨g, hg⟩ := s.sep
  let T : Module.End (QpBar p) ((G → QpBar p) ⧸ M) :=
    M.mapQ M (rightTranslate g) (fun _ h => rightTranslate_mem_of_mem h g)
  refine Module.End.eigenvectors_linearIndependent' T (fun j => cycloPow ℚ p j.val g)
    (hg.comp Fin.val_injective) _ (fun j => ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩)
  · rw [← map_smul]
    apply congrArg M.mkQ
    funext x
    exact (map_mul (cycloPow ℚ p j.val) x g).trans (mul_comm ..)
  · exact fun e => hc _ ((Submodule.Quotient.mk_eq_zero _).mp e)

lemma forced (hc : ClearSky f) (k : ℕ)
    (x : d.R.ι → d.K) (y : Fin k → d.K)
    (ann : ∀ g : G, (∑ i, d.R.col g i * x i) + ∑ j, s.chi k g j * y j = 0) :
    y = 0 := by
  have step (g : G) := congrArg d.j (ann g⁻¹)
  have term (g : G) (i) :
      d.j (d.R.col g⁻¹ i) = ι (E₀.emb d.γ) * rightTranslate (d.R.frame i) f g := by
    rw [Rows.col_apply, inv_inv, Rows.coeff_comm, d.coeff]
    rfl
  simp only [map_add, map_zero, map_sum, map_mul, term, chi, inv_inv, s.eq] at step
  have eq :
      (∑ j, d.j (y j) • ⇑(cycloPow ℚ p j.val)) =
        -(∑ i, d.j (x i) • ι (E₀.emb d.γ) • rightTranslate (d.R.frame i) f) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    funext g
    simpa [mul_comm] using step g
  have mem : (∑ j, d.j (y j) • ⇑(cycloPow ℚ p j.val)) ∈ translateSpan f := by
    rw [eq]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun _ _ =>
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (rightTranslate_mem f _)))
  funext j
  apply (map_eq_zero d.j).mp
  refine Fintype.linearIndependent_iff.mp (s.independent hc k) (fun j => d.j (y j)) ?_ j
  simp_rw [← map_smul, ← map_sum]
  exact (Submodule.Quotient.mk_eq_zero _).mpr mem

lemma top (hc : ClearSky f) (k : ℕ) :
    Submodule.span d.K (Set.range (s.belt k)) = ⊤ := by
  by_contra ne
  obtain ⟨L, hn, h⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr ne)
  let x i := L (Pi.basisFun _ _ (.inl i))
  let y j := L (Pi.basisFun _ _ (.inr j))
  have eq (v) : L v =
      (∑ i, v (.inl i) * x i) + ∑ j, v (.inr j) * y j := by
    conv_lhs => rw [← (Pi.basisFun _ _).sum_repr v]
    rw [map_sum, Fintype.sum_sum_type]
    simp only [Pi.basisFun_repr, map_smul, smul_eq_mul, x, y]
  have ann (g) : L (s.belt k g) = 0 := h (Submodule.subset_span ⟨g, rfl⟩)
  simp only [eq, belt, Sum.elim_inl, Sum.elim_inr] at ann
  have yz := s.forced hc k x y ann
  simp only [yz, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at ann eq
  refine hn (LinearMap.ext fun v => ?_)
  rw [eq, LinearMap.zero_apply]
  change (∑ i, v (.inl i) * x i) = 0
  suffices ∀ w : d.R.ι → d.K, (∑ i, w i * x i) = 0 from this _
  intro w
  have mem : w ∈ Submodule.span d.K (Set.range d.R.col) := by rw [Rows.span_col]; trivial
  induction mem using Submodule.span_induction with
  | mem w hw => obtain ⟨g, rfl⟩ := hw; exact ann g
  | zero => simp
  | add _ _ _ _ a b => simp [add_mul, Finset.sum_add_distrib, a, b]
  | smul _ _ _ a => simp [mul_assoc, ← Finset.mul_sum, a]

lemma basis_of_top {J : Type} [Fintype J] (v : G → J → K)
    (span : Submodule.span K (Set.range v) = ⊤)
    (norm : ∀ g, ‖v g‖ ≤ 1) :
    ∃ g : J → G, ∃ q, ApproxBasis (v ∘ g) q := by
  let B := Module.Basis.ofSpan span.ge
  let e := (Pi.basisFun K J).indexEquiv B
  choose g eq using fun i => Module.Basis.ofSpan_subset span.ge ⟨e i, rfl⟩
  exact ⟨g, ApproxBasis.of_linearIndependent (fun _ => norm _) (by
    rw [show v ∘ g = B ∘ e from funext eq]
    exact B.linearIndependent.comp e e.injective)⟩

lemma norm_chi (k g j) : ‖s.chi k g j‖ = 1 := by simp [chi, norm_pow, s.norm]

lemma bases (hc : ClearSky f) (k : ℕ) :
    ∃ a b q, ApproxBasis (s.belt k ∘ a) q ∧ ApproxBasis (d.R.row ∘ b) q := by
  obtain ⟨a, x, hx⟩ := basis_of_top _ (s.top hc k) (fun g =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by
      rintro (i|j)
      · exact (norm_le_pi_norm (d.R.col g) i).trans (d.R.norm_col_le _)
      · exact (s.norm_chi k g j).le))
  obtain ⟨b, y, hy⟩ := basis_of_top _ d.R.span_row d.R.norm_row_le
  exact ⟨a, b, max x y, hx.mono (le_max_left ..), hy.mono (le_max_right ..)⟩

open Word
structure Holds (n : ℕ) (L : GField) : Prop where
  coeff {x y} : L.proj x = L.proj y → d.R.Congr n x y
  red {x y} : L.proj x = L.proj y → red n (s.u x) = red n (s.u y)

lemma rpow (n j g) : Red (s.u g ^ j) (red n (s.u g) ^ j) :=
  (red_self (s.norm _).le).pow _

lemma press (hc : ClearSky f) (k : ℕ) :
    ∃ q, ∀ L, s.Holds (q+1) L → Nonempty (Press d.R L (s.chi k) q) := by
  obtain ⟨a, b, q, hx, hy⟩ := s.bases hc k
  refine ⟨q, fun L h => ⟨⟨⟨L.proj ∘ a, _, hx, fun i g hg => ?_⟩,
    ⟨L.proj ∘ b, _, hy, fun _ _ hg => (h.coeff hg).row_dist⟩⟩⟩⟩
  apply (dist_pi_le_iff (by positivity)).mpr
  rintro (j|j)
  · exact (dist_le_pi_dist (d.R.col g) (d.R.col (a i)) j).trans (h.coeff hg).col_dist
  · rw [dist_eq_norm_sub]
    apply ((s.rpow (q+1) j.val g⁻¹).eq_iff (s.rpow _ _ (a i)⁻¹)).mp
    rw [h.red (show L.proj g⁻¹ = L.proj (a i)⁻¹ by simpa using congrArg Inv.inv hg)]

lemma bridge {k a n m : ℕ} {L : GField} {bad : Set (FinPlace ℚ)}
    (an : a ≤ n) (nm : n ≤ m) (h : s.Holds m L)
    {t : FinPlace ℚ → 𝓞 E₀}
    (data : ∀ q ∉ bad, d.R.coeff q.aFrob = d.c.emb (t q) ∧ s.u q.aFrob = q.q) :
    Bridge d.c d.R (s.chi k) t bad L a n := by
  constructor
  · rintro g w q ⟨hq, x, hx⟩
    rw [← ((h.coeff hx).mono nm).coeff, mul_assoc, d.R.coeff_comm, mul_assoc, inv_mul_cancel,
      mul_one, (data _ hq).1]
    exact (red_val (d.c.int (t q)))
  · rintro g w q ⟨hq, x, hx⟩ j
    let z := w⁻¹*(x*q.aFrob*x⁻¹)
    have hz : L.proj g⁻¹ = L.proj z := by
      rw [map_mul, hx, ← map_mul, inv_mul_cancel_left]
    have hr : red a (s.u g⁻¹) = red a (s.u z) := by
      simpa only [reduce_red] using congrArg (reduce (an.trans nm)) (h.red hz)
    have eq : s.u z = s.u w⁻¹ * q.q := by
      rw [map_mul, mul_assoc x, map_mul, mul_comm (s.u x), ← map_mul, mul_assoc, inv_mul_cancel,
        mul_one, (data _ hq).2]
    have rq : Red (q.q : d.K) (q.q : Word d.K a) := ⟨q.q, by simp, by simp⟩
    rw [redVec_apply, redVec_apply, chi, chi, (s.rpow ..).eq, (s.rpow ..).eq, hr, eq,
      ((red_self (s.norm _).le).mul rq).eq, mul_pow]

def scalar : G →* Module.End d.K (Unit → d.K) :=
  (algebraMap d.K (Module.End d.K (Unit → d.K))).toMonoidHom.comp s.u

def rows : Rows G d.K where
  ι := Unit
  row g _ := s.u g
  frame _ := 1
  row_frame i := by ext j; cases i; cases j; simp
  continuous_row := continuous_pi (fun _ => s.continuous)
  norm_row_le g := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => (s.norm g).le)
  act := s.scalar
  act_row g h := by ext; exact (map_mul s.u g h).symm
  right := s.scalar
  right_row g h := by ext; exact (mul_comm _ _).trans (map_mul s.u g h).symm
  gram := LinearEquiv.refl _ _
  coeff := s.u
  dot_gram g h := by simp [dotProduct]
  coeff_comm g h := by simp [mul_comm]
  norm_coeff_le g := (s.norm g).le
  exists_norm_coeff := ⟨1, s.norm _⟩

lemma finite : s.rows.rep.FinitelyRamified :=
  s.quiet.mono (fun q h i hi => by
    change algebraMap d.K (Module.End d.K (Unit → d.K)) (s.u (q.loc.galMap i)) = 1
    rw [h i hi, map_one])

include s in
lemma staff (rd : CP.LinearRD) (hf : FrobeniusFunction f) (hc : ClearSky f)
    (t : FinPlace ℚ → 𝓞 E₀)
    (data : ∀ᶠ q in cofinite, d.R.coeff q.aFrob = d.c.emb (t q)) (k : ℕ) :
    Nonempty (Staff d.c d.R t k) := by
  obtain ⟨q, p⟩ := s.press hc k
  obtain ⟨bad, sub, hfin, U, u⟩ := CP.tower d.R s.rows rd (d.finite hf) s.finite _
    (mem_cofinite.mp (data.and s.frob))
  have holds (n) : s.Holds n (U.field n) :=
    ⟨fun e => U.covers n e, fun e => (u n e).coeff⟩
  obtain ⟨frame⟩ := p _ (holds _)
  refine ⟨⟨bad, hfin, U.field (q+1), _, _, frame, fun B => ?_⟩⟩
  let c := max 0 U.factor
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (c*(B+q+2))] with T high top a n h hn
  refine ⟨U.field (n+q+1), U.mono (by omega), ⟨U.unram _, (U.rd _).trans ?_⟩,
    s.bridge h (by omega) (holds _) (fun v hv => by_contra fun e => hv (sub e))⟩
  push_cast
  rw [Real.rpow_two]
  have lt : (n:ℝ)+q+1+1 ≤ (B+q+2)*T := by nlinarith [(show 0 ≤ (q:ℝ) by positivity)]
  apply (mul_le_mul (le_max_right 0 _) lt (by positivity) (le_max_left ..)).trans
  rw [← mul_assoc, sq]
  exact mul_le_mul_of_nonneg_right top (by linarith)

end Second
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
