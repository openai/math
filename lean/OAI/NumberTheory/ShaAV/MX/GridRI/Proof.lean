module

public import OAI.NumberTheory.ShaAV.MX.GridRI.Kit
public import OAI.NumberTheory.ShaAV.MX.RI.WordLocalKit
public import OAI.NumberTheory.ShaAV.MX.Eval.Short
public import OAI.NumberTheory.ShaAV.Torus.API
import OAI.NumberTheory.ShaAV.MX.Eval.Formula
import OAI.NumberTheory.ShaAV.MX.GridRI.Identities
import OAI.NumberTheory.ShaAV.MX.GridRI.Lift


noncomputable section
namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC Filter
open MvPowerSeries hiding X

namespace GridRI

variable [NNData] (X : AV) (b : X.ι → ℂ) (l m : ℕ) {I : Type} (g : I → X)

local notation "R" => MvPowerSeries (Fin X.g) ℂ

/-- Upstairs words as power series at each point of the grid. -/
private def words (x : X) (i : I) (a : Upstairs X l m) : R :=
  packet X b l (m+0) (g i + x) (atom X l m 0 (a, Fin.elim0))

variable [X.Standard]

private lemma words_eq (x : X) (i : I) (a : Upstairs X l m) :
    let p := packetPoint X l (g i + x)
    words X b l m g x i a =
      (∏ j, p.coord (a j)) * (p.form (4 ^ l) (frame X b l))⁻¹ ^ m := by
  rw [words, packet, frameEval_atom]
  simp

private lemma split_eval [PathKit]
    (hg : ∀ i, (2 ^ l : ℕ) • g i = 0) (x : X) (n N : ℕ) :
    atomEval X b l m n N g x =
      up X.wt N (words X b l m g x)
        (wordSeries X b (X.lift ((2 ^ l : ℕ) • x) + X.param.arc 0)) := by
  ext i a
  rw [atomEval_apply, up, Matrix.of_apply, words_eq, wordSeries, packet,
    frameEval_atom, nsmul_packetPoint, smul_add, hg, zero_add]

omit [NNData] in
private lemma dot_eq (p : X.Arc (Fin X.g)) :
    Cone.dot X b (Cone.iter X l p.coord) = p.form (4 ^ l) (frame X b l) := by
  rw [Cone.iter_coord, Cone.dot_smul, form_frame]
  rfl

private lemma separates [DecidableEq I] {K : OAI.NumberTheory.ShaFiniteness.Amb} [Fintype (Tests X K)]
    (hX : X.Defined K)
    (hm : m = Fintype.card (Fin l × Tests X K))
    (hi : Function.Injective g) (hg : ∀ i, (2 ^ l : ℕ) • g i = 0)
    (hr : ∀ i, X.Rat K (g i))
    {L : Tests X K → X.ι → ℂ} (h0 : ∀ t, L t ⬝ᵥ X.coord 0 = 1)
    (ht : ∀ t, L t ⬝ᵥ X.coord t.val = 0)
    {c} (hc : Expansion X R l m b L c)
    (x : X) (hx : b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x) ≠ 0) :
    Separates (words X b l m g x) c := by
  let p (i) := packetPoint X l (g i + x)
  let f (i) := (p i).form (4 ^ l) (frame X b l)
  have hu (i) : IsUnit (f i) := by
    refine form_frame_unit X b l _ ?_
    simpa [p, smul_add, hg] using hx
  intro i j
  trans separator X l b L (p i).coord (p j).coord * ((f i)⁻¹ * (f j)⁻¹)^m
  · rw [hc, mul_pow]
    simp only [words_eq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    dsimp [f,p]
    ring
  split_ifs with hij
  · subst j
    rw [separator_diag X l b h0, ← hm, dot_eq, ← mul_pow, pow_two,
      mul_mul_mul_comm, series_cancel (hu i), one_mul, one_pow]
  · rw [separator_zero X l b hX ht (sub_ne_zero.mpr (hi.ne hij)) (hX.rat_sub (hr i) (hr j))
      (by rw [smul_sub, hg, hg, sub_self]), zero_mul]
    dsimp [p]
    rw [packetPoint, packetPoint, add_sub_add_right_eq_sub,
      ← PV.Inf.lift_sub, add_sub_add_right_eq_sub]

end GridRI

namespace GridRI

private lemma tighten (m T e r : ℕ) (hT : 0 < T) :
    ∀ᶠ n : ℕ in atTop,
      ∀ N, T * N ≤ (T-1) * e * (m+n) → N + r * e ≤ n * e := by
  filter_upwards [eventually_ge_atTop ((T-1) * m + T * r)] with n hn N h
  refine Nat.le_of_mul_le_mul_left ?_ hT
  calc
    _ = T * N + T * (r * e) := mul_add ..
    _ ≤ _ := Nat.add_le_add_right h _
    _ = ((T-1) * n + ((T-1) * m + T * r)) * e := by ring
    _ ≤ ((T-1) * n + n) * e := by gcongr
    _ = _ := by rw [← Nat.succ_mul, show (T-1).succ = T by omega, mul_assoc]

private lemma card_bound [NNData] (X : AV) (N : ℕ) :
    (Fintype.card (Taylor.idx X.wt N) : ℝ) ≤ Real.exp (X.g * (N : ℝ)) := by
  let f : Taylor.idx X.wt N → Fin X.g → Fin (N+1) :=
    fun d i => ⟨d.val i, Nat.lt_succ_of_le (d.val.le_degree i |>.trans
      ((Taylor.degree_le_weight X.wt_pos d.val).trans d.property))⟩
  have hf : Function.Injective f := fun _ _ h =>
    Taylor.idx.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  calc
    _ ≤ ((N : ℝ) + 1) ^ X.g := by
      have h := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fun, Fintype.card_fin] at h
      exact_mod_cast h
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

private lemma cost_bound {b s e g l T n N r d u : ℝ}
    (hb : 0 ≤ b) (hs : 0 ≤ s) (he : 0 ≤ e) (hg : 0 ≤ g)
    (hl : 0 ≤ l) (hn : 0 ≤ n) (hN : N ≤ n * e)
    (hr : d + s * (l+1) * r + u ≤ n) :
    b * T^4 * n + (d + s * (l+1) * (r+N) + u) + g * N ≤
      (1 + b + s * e + g * e) * (T^4 + l + 1) * n := by
  calc
    _ = d + s * (l+1) * r + u + b * T^4 * n + s * (l+1) * N + g * N := by ring
    _ ≤ n + b * T^4 * n + s * (l+1) * (n * e) + g * (n * e) := by gcongr
    _ ≤ _ := by rw [← sub_nonneg]; ring_nf; positivity

private lemma exceptional {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p)
    {A B : Set Nat.Primes} (ha : A.Finite) (hb : B.Finite) :
    ∃ S : Set Nat.Primes, S.Finite ∧ A ⊆ S ∧ B ⊆ S ∧ ∀ p ∉ S, P p :=
  ⟨(A ∪ B) ∪ {p | ¬P p}, (ha.union hb).union (eventually_cofinite.mp h),
    fun _ hp => .inl (.inl hp), fun _ hp => .inl (.inr hp),
    fun _ hp => not_not.mp fun e => hp (.inr e)⟩

end GridRI

open GridRI in
/-- Global short and local integral right inverses on a grid. -/
public theorem gridRIKit
    [NNData] [NNTheory] [TorusKit] [MetricKit] [PathKit] [EvalKit]
    [WordKit] [WordLocalKit] :
    GridRIKit where
  exists_ri X _ _ _ F _ hF := by
    -- Uniform cost constant, and exceptional primes for all three inputs:
    -- downstairs interpolation, separator, evaluation.
    obtain ⟨_, h₁, c, hc, origin⟩ := WordKit.origin X F hF
    obtain ⟨_, h₂, expansion⟩ := expansion_short X (MvPowerSeries (Fin X.g) ℂ)
    obtain ⟨S, hS, s₁, s₂, good⟩ := exceptional
      ((evalSlack X).cofinite.and (WordLocalKit.translated X)) h₁ h₂
    let s := (evalSlack X).bound
    have hs : 0 ≤ s := (evalSlack X).bound_pos.le
    refine ⟨S, hS, 1 + c + s * X.e + X.g * X.e, by positivity, ?_⟩
    intro K _ b hK hb l I _ g hi hg hr
    -- Fix separator and its costs d (coefficients), u (number of upstairs words).
    have hX := hF.mono hK
    haveI := finite_tests X K
    letI := Fintype.ofFinite (Tests X K)
    let m := Fintype.card (Fin l × Tests X K)
    obtain ⟨L, h0, ht, D, hD, d, hd⟩ := expansion K b hX hb l m rfl
    have sep := separates X b l m g hX rfl hi hg hr h0 ht hD
    have hshort (a t) : Short K S d (D a t) := (hd a t).scale le_rfl s₂
    let u : ℝ := Fintype.card (Upstairs X l m)
    have hu : (Fintype.card (Upstairs X l m) : ℝ) ≤ Real.exp u :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
    refine ⟨m, fun T hT => ?_⟩
    -- Take n sufficiently large also to absorb all fixed costs.
    filter_upwards [origin K b hK hb m T hT, tighten m T X.e (X.jetSlack+2) hT,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop
        (d + s * (l+1) * (4^l * m) + u)] with n ho ht' hcost N hN
    constructor
    · rw [split_eval X b l m g hg, smul_zero, PV.Inf.lift_zero, zero_add]
      have hn : (N : ℝ) ≤ n * (X.e : ℝ) := by
        exact_mod_cast Nat.le_of_add_right_le (ht' N hN)
      refine (lift_short _ _ _ (sep 0 (by rw [smul_zero, hb.zero]; exact one_ne_zero))
        hu (card_bound X N) hshort ?_
        ((ho N hN).mono (fun _ h => h.scale le_rfl s₁))).mono
        (fun _ h => h.mono (cost_bound hc hs (by positivity) (by positivity) (by positivity)
          (by positivity) hn hcost))
      intro i a t
      rw [words, add_zero (g i)]
      refine (hb.short_packet hX (fun p hp => (good p hp).1) (hr i) (hg i) _ _).mono ?_
      rw [Nat.cast_zero, add_zero]
      change s * _ * _ ≤ _
      gcongr
      exact (Taylor.degree_le_weight X.wt_pos _).trans t.property
    · intro p hp e x hx
      obtain ⟨unit, transl⟩ := good p hp
      have hint (i) := (hb.bound' (.fin e) i).trans_eq (unit e)
      rw [split_eval X b l m g hg]
      refine lift_integral _ _ _ (sep x (budget_one hx).ne)
        ((cpInt p).toSubring.comap e.toRingHom)
        (fun a t => (hshort a t).integral e hp) ?_
        ((transl e b _ hint hx n N).2 (ht' N hN))
      intro i a t
      exact hb.integral_atomEval (unit e) hx hg N (i,t) (a, Fin.elim0)

end SAV.MX
