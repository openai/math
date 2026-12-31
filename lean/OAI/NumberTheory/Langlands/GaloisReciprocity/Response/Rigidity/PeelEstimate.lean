module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.PeelSetup

/-!
# Column peeling and propagation of joint responses
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

open Probability.Langlands

open PeelGeo

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : Type} [MetricSpace X]

section
omit [DecidableEq ι]
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- Darboux-dual layout. -/
def Compatible (A B : M →ₗ[ℂ] Vec ι) : Prop :=
  ∀ v w, ⟪A v, B w⟫_ℂ = ⟪v, w⟫_ℂ + ⟪A v, A w⟫_ℂ

lemma Compatible.inj {A B : M →ₗ[ℂ] Vec ι} (h : Compatible A B) :
    Function.Injective A := by
  refine (injective_iff_map_eq_zero A).mpr ?_
  intro v hv
  have he := h v v
  rw [hv, inner_zero_left, inner_zero_left, add_zero] at he
  exact inner_self_eq_zero.mp he.symm

variable {A B : M →ₗ[ℂ] Vec ι} {v : M}

private lemma Compatible.self (h : Compatible A B) (hv : ‖v‖ = 1) :
    ⟪A v, B v⟫_ℂ = ((1 + ‖A v‖ ^ 2 : ℝ) : ℂ) := by
  rw [h, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv]
  simp

private lemma exists_perp [FiniteDimensional ℂ M] {r : ℕ} (u : Module.Basis (Fin r) ℂ M)
    (h : Compatible A B) (hv : ‖v‖ = 1) :
    ∃ (s : ℕ) (d : Fin s → M), r = 1 + s ∧ LinearIndependent ℂ d ∧
      ∀ i, ⟪A (d i), B v⟫_ℂ = 0 := by
  let f := (innerₛₗ ℂ (B v)).comp A
  have hne : f ≠ 0 := by
    intro hf
    have he : ⟪A v, B v⟫_ℂ = 0 := by
      rw [inner_eq_zero_symm]
      change f v = 0
      rw [hf]; rfl
    rw [h.self hv] at he
    have : (1 + ‖A v‖ ^ 2 : ℝ) ≠ 0 := by positivity
    exact this (by exact_mod_cast he)
  let d := Module.finBasis ℂ f.ker
  refine ⟨_, f.ker.subtype ∘ d, ?_, d.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
  · have hr := f.finrank_range_add_finrank_ker
    rw [Module.finrank_eq_card_basis u,
      LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hne)] at hr
    simpa using hr.symm
  · intro i
    rw [inner_eq_zero_symm]
    exact LinearMap.mem_ker.mp (d i).property

private lemma square_diff (h : Compatible A B) (hv : ‖v‖ = 1) (z : Vec ι) :
    let f := fun e => ⟪Herm.square (A v), Herm.square e⟫_ℝ / (1 + ‖A v‖ ^ 2)
    f (B v + z) + -f (B v) + -f z = 2 * (⟪A v, z⟫_ℂ).re := by
  simp only [Herm.inner_square_square, inner_add_right, h.self hv]
  generalize ⟪A v, z⟫_ℂ = w
  generalize hr : 1 + ‖A v‖ ^ 2 = t
  have ht : t ≠ 0 := by rw [← hr]; positivity
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

end

variable [PeelGeo] [CAT0 X] [CompleteSpace X]
  {p : X} {b : Bath ι p}
  {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {r : ℕ}

-- Pure quantitative peel in one comparison. Invoke lim tests later.

private def err (s t : ℝ) : ℝ := √(2 * (√(2 + 2 * t) * √s))

private lemma peel_aux (s : ℝ) (j x y r : Tits X)
    (hj : dist j 0 ^ 2 = 1 + s)
    (hx : dist x 0 ^ 2 = 1) (hy : dist y 0 ^ 2 = 1)
    (hr : dist r 0 ^ 2 = s)
    (hxj : 1 ≤ x.tpair j p) (hrj : s ≤ r.tpair j p) (hry : 0 ≤ r.tpair y p)
    (H : Herm ι) (hz : r.tpair (b.plus H) p = 0) :
    x.tpair (b.plus H) p ≤ j.tpair (b.plus H) p + err s (x.tpair y p) * ‖H‖ := by
  have hup := (geo b).sum_bound 0 x y r (2 + 2 * x.tpair y p) (by
    rw [dist_self, hx, hy, (geo b).zero, (geo b).zero]; linarith)
  have hs : dist r 0 = √s := by rw [← hr, Real.sqrt_sq dist_nonneg]
  rw [(geo b).symm 0, (geo b).zero, hs, (geo b).symm y] at hup
  have h := (geo b).sum_bound j x r (b.plus H) (2 * (√(2 + 2 * x.tpair y p) * √s)) (by
    rw [hj, hx, hr]; linarith)
  rwa [hz, add_zero, (geo b).speed] at h

variable {g : Graph b M} (u : Module.Basis (Fin r) ℂ M) {A B : M →ₗ[ℂ] Vec ι} {v : M}

private def test (v : M) (x : Vec ι) (S : Comparison g) (H : Herm ι) : ℝ :=
  (S.lo.line v x).tpair (S.bath.plus H) S.q

private def opp (v : M) (x : Vec ι) (S : Comparison g) : ℝ :=
  (S.lo.line v x).tpair (S.hi.line v x) S.q

private lemma peel_one [Theory] [FiniteDimensional ℂ M] (S : Comparison g)
    (h : Compatible A B) (hv : ‖v‖ = 1) (z : Vec ι) :
    test v (A v) S (Herm.cross (B v) z) ≤
      (joint g u A).tpair (b.plus (Herm.cross (B v) z)) p +
        err ((r:ℝ) - 1) (opp v (A v) S) * ‖Herm.cross (B v) z‖ := by
  obtain ⟨s, d, hr, hd, hp⟩ := exists_perp u h hv
  have hrs : (r:ℝ) = 1 + s := by exact_mod_cast hr
  rw [joint_common g u S.common h.inj, show (r:ℝ) - 1 = s by linarith]
  have hv' : v ≠ 0 := by rintro rfl; simp at hv
  have hx : A v ≠ 0 := fun he => hv' (h.inj (he.trans (map_zero A).symm))
  have hAd := ind h.inj hd
  refine peel_aux _ _ (S.lo.line v (A v)) (S.hi.line v (A v)) (S.lo.ep d (A ∘ d))
    ((joint_sq _ _ h.inj).trans hrs) (line_sq _ _ hx) (line_sq _ _ hx)
    (S.lo.sq d hAd) (joint_lower_line _ _ h.inj hv') (joint_lower _ _ h.inj d hd) ?_ _
    (Theory.tpair_cross S.lo d hAd _ _ hp)
  refine le_trans ?_ ((geo S.bath).lower ..)
  apply S.dual.pair d hAd _ (linearIndependent_unique_iff.mpr hx)
  intro i _
  exact (h _ _).symm.trans (hp i)

omit [CAT0 X] [CompleteSpace X] in
private lemma square_limit {x : Vec ι} {S : ℕ → Comparison g}
    (h : ∀ e : Vec ι, ‖e‖ = 1 → ∀ H, (H = Herm.square e ∨ H = -Herm.square e) →
      Tendsto (fun n => test v x (S n) H) atTop
        (𝓝 (⟪Herm.square x, H⟫_ℝ / (1 + ‖x‖ ^ 2))))
    (e : Vec ι) (H : Herm ι) (hH : H = Herm.square e ∨ H = -Herm.square e) :
    Tendsto (fun n => test v x (S n) H) atTop
      (𝓝 (⟪Herm.square x, H⟫_ℝ / (1 + ‖x‖ ^ 2))) := by
  by_cases he : e = 0
  · subst e
    simp at hH
    subst H
    simp [test, plus_zero]
  have hpos := norm_pos_iff.mpr he
  let e' := ‖e‖⁻¹ • e
  have he' : ‖e'‖ = 1 := by
    unfold e'
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hpos.ne']
  have hs : ‖e‖ ^ 2 • Herm.square e' = Herm.square e := by
    rw [← Herm.square_smul_real, smul_inv_smul₀ hpos.ne']
  obtain ⟨K, hK, rfl⟩ : ∃ K, (K = Herm.square e' ∨ K = -Herm.square e') ∧
      H = ‖e‖ ^ 2 • K := by
    rcases hH with rfl|rfl
    · exact ⟨_, Or.inl rfl, hs.symm⟩
    · exact ⟨_, Or.inr rfl, by rw [smul_neg, hs]⟩
  rw [inner_smul_right, mul_div_assoc]
  refine ((h e' he' K hK).const_mul _).congr' (Eventually.of_forall fun n => ?_)
  exact ((geo (S n).bath).smul _ _ (sq_nonneg _)).symm

variable [Theory] [FiniteDimensional ℂ M]

private lemma joint_cross_transfer (h : Compatible A B) (hv : ‖v‖ = 1)
    (ht : Transfers g v) (z : Vec ι) :
    2 * (⟪A v, z⟫_ℂ).re ≤ (joint g u A).tpair (b.plus (Herm.cross (B v) z)) p := by
  have hx : A v ≠ 0 := by
    intro he
    have : v = 0 := h.inj (he.trans (map_zero A).symm)
    simp [this] at hv
  obtain ⟨S, hS⟩ := ht
  obtain ⟨ho, hs⟩ := hS (A v) hx
  change Tendsto (fun n => opp v (A v) (S n)) _ _ at ho
  let H := Herm.cross (B v) z
  have hr : Tendsto (fun n => (joint g u A).tpair (b.plus H) p +
        err ((r:ℝ) - 1) (opp v (A v) (S n)) * ‖H‖) atTop
      (𝓝 ((joint g u A).tpair (b.plus H) p)) := by
    unfold err
    have hlim := (((((ho.const_mul 2).const_add 2).sqrt.mul_const (√((r:ℝ) - 1))).const_mul 2
      ).sqrt.mul_const ‖H‖).const_add ((joint g u A).tpair (b.plus H) p)
    simp only [show (2:ℝ) + 2 * (-1) = 0 by norm_num, Real.sqrt_zero, zero_mul, mul_zero,
      add_zero] at hlim
    exact hlim
  have sq := square_limit (v := v) (x := A v) (S := S) hs
  have hl := ((sq (B v + z) _ (Or.inl rfl)).add (sq (B v) _ (Or.inr rfl))).add
    (sq z _ (Or.inr rfl))
  rw [inner_neg_right, inner_neg_right, neg_div, neg_div, square_diff h hv] at hl
  refine le_of_tendsto_of_tendsto' hl hr fun n => le_trans ?_ (peel_one u (S n) h hv z)
  have add (K L : Herm ι) :
      test v (A v) (S n) K + test v (A v) (S n) L ≤ test v (A v) (S n) (K + L) :=
    (geo (S n).bath).add _ K L
  have e : Herm.cross (B v) z =
      Herm.square (B v + z) + -Herm.square (B v) + -Herm.square z := by
    rw [Herm.square_add]
    abel
  rw [e]
  exact (add_le_add (add ..) le_rfl).trans (add ..)

lemma joint_cross (hspan : Submodule.span ℂ {w | ‖w‖ = 1 ∧ Transfers g w} = ⊤)
    (h : Compatible A B) (v : M) (z : Vec ι) :
    2 * (⟪A v, z⟫_ℂ).re ≤ (joint g u A).tpair (b.plus (Herm.cross (B v) z)) p := by
  have hv : v ∈ Submodule.span ℂ {w | ‖w‖ = 1 ∧ Transfers g w} := by rw [hspan]; trivial
  induction hv using Submodule.span_induction generalizing z with
  | mem v hv => exact joint_cross_transfer u h hv.1 hv.2 z
  | zero =>
    have h0 : Herm.cross 0 z = 0 := by
      rw [Herm.cross_comm]; exact map_zero (Herm.crossRight z)
    simp [h0, plus_zero]
  | add x y _ _ ih ih' =>
    rw [map_add, map_add, inner_add_left, Complex.add_re, mul_add,
      Herm.cross_comm, Herm.cross_add, Herm.cross_comm z, Herm.cross_comm z]
    exact (add_le_add (ih z) (ih' z)).trans ((geo b).add ..)
  | smul c v _ ih =>
    rw [map_smul, map_smul, Herm.cross_smul_swap, inner_smul_left,
      ← inner_smul_right]
    exact ih _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
