module

public import OAI.NumberTheory.Langlands.GammaError
import OAI.NumberTheory.Langlands.TensorPP.TripleLaws
import OAI.NumberTheory.Langlands.WireSys.Triple
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.IndepPair.Stripe

/-!
# Washing sections through an intrinsic seam

Peeling estimate in the full product, formulated as asymptotic
inclusions (directed gap divided by the seam size tends to zero).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Wash

open Combinatorics.Langlands

open scoped Ac Topology
open WireSys

section

variable {C : Ac} [Tensor C] (S : WireSys C) {L R X : C}

/-- The scalar error. -/
def ash (M : S.pred L) (D : S.pred (L ⊗ₒ R)) (n : S.pred R) : ℝ :=
  gap (S.ten.cyl R M) (D ⊔ S.ten.lcyl L n)

/-- The error for the pair `z w` of cuts. -/
def dust (M : S.pred L) (D : S.pred (L ⊗ₒ R)) (n : S.pred R)
    (z : S.pred (L ⊗ₒ X)) (w : S.pred (R ⊗ₒ X)) : ℝ :=
  gap (S.ten.rect M w) (S.ten.cyl12 X D ⊔
    (S.ten.cyl13 R z ⊓ S.ten.lcyl L (S.ten.cyl X n)))

variable {S} {U : WireSys C}

theorem ash_app (f : S.Emb U) (M : S.pred L) (D : S.pred (L ⊗ₒ R)) (n : S.pred R) :
    ash U (f M) (f D) (f n) = ash S M D n := by
  rw [ash, ash, ← Emb.app_cyl, ← Emb.app_lcyl, ← RawPP.Hom.app_sup, Emb.gap_app]

theorem dust_app (f : S.Emb U) (M : S.pred L) (D : S.pred (L ⊗ₒ R)) (n : S.pred R)
    (z : S.pred (L ⊗ₒ X)) (w : S.pred (R ⊗ₒ X)) :
    dust U (f M) (f D) (f n) (f z) (f w) = dust S M D n z w := by
  unfold dust TensorPP.cyl13 TensorPP.cyl12
  rw [← f.app_rect, ← f.app_cyl, ← f.app_cyl, ← f.app_cyl, ← f.app_lcyl,
    ← f.app_map, ← f.app_map, ← f.app_map, ← f.app_inf, ← f.app_sup, f.gap_app]

end

private theorem gap_est {L : Type*} [Lattice L] [Ranked L] {x y W : L}
    (hx : x ≤ W) (hy : y ≤ W) (t z : L) :
    gap x (y ⊔ z) ≤ gap x (y ⊔ t) + gap (t ⊓ W) z := by
  refine (gap_triangle x ((y ⊔ t) ⊓ W) _).trans (add_le_add ?_ ?_)
  · simpa only [gap_eq_zero.mpr hx, add_zero] using gap_inf₂_right x (y ⊔ t) W
  · rw [sup_inf_assoc_of_le _ hy]
    simpa only [gap_self, zero_add] using gap_sup₂ y (t ⊓ W) y z

section

variable {C : Ac} [Tensor C] (S : WireSys C) {L R X : C}

private theorem dust_le (M : S.pred L) (D : S.pred (L ⊗ₒ R)) (n : S.pred R)
    (z : S.pred (L ⊗ₒ X)) (w : S.pred (R ⊗ₒ X)) (W : S.pred (L ⊗ₒ R ⊗ₒ X))
    (hx : S.ten.lcyl L w ≤ W) (hy : S.ten.cyl12 X D ≤ W) :
    dust S M D n z w ≤
      S.mass X * ash S M D n +
      gap (S.ten.lcyl L (S.ten.cyl X n) ⊓ W)
        (S.ten.cyl13 R z ⊓ S.ten.lcyl L (S.ten.cyl X n)) := by
  have h : S.ten.rect M w ≤ W := inf_le_right.trans hx
  refine (gap_est h hy (S.ten.lcyl L (S.ten.cyl X n)) _).trans (add_le_add ?_ le_rfl)
  refine (gap_mono_left inf_le_left _).trans_eq ?_
  have hg := (S.rankCyl12 X).gap_apply (S.ten.cyl R M) (D ⊔ S.ten.lcyl L n)
  rw [map_sup] at hg
  simp only [rankCyl12_apply, TensorPP.cyl12_cyl, TensorPP.cyl12_lcyl, rankCyl12_scale] at hg
  exact hg

private theorem residue [S.Independent]
    (p : S.pred X) (n k : S.pred R) (h : k ⊓ n = ⊥) (w : S.pred (R ⊗ₒ X)) :
    gap (S.ten.cyl X n ⊓ (w ⊔ S.ten.cyl X k)) (S.ten.lcyl R p) ≤
      gap w (S.ten.lcyl R p ⊔ S.ten.cyl X k) := by
  have hi : S.ten.cyl X n ⊓ (S.ten.lcyl R p ⊔ S.ten.cyl X k) ≤ S.ten.lcyl R p := by
    have hh := (S.pair R X).rect_inf_stripe n ⊤ k p
    rw [IndepPair.rect_top, inf_comm n k, h, IndepPair.bot_rect, top_inf_eq,
      bot_sup_eq] at hh
    rw [sup_comm]
    exact hh.le.trans inf_le_right
  refine (gap_anti_right hi _).trans ((gap_inf₂ ..).trans ?_)
  rw [gap_self, zero_add, gap_eq, sup_assoc, sup_eq_right.mpr le_sup_right, gap_eq]

end

open FundamentalCurve ArithmeticIntersections Arith Filter

variable [GammaAPI] [ActiveAPI] [HaveTiltTrick] [ChargeTensorAPI]
    {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B}
    [T.Valid] [SecondCountableTopology T.K]
    (A : T.Atlas) [A.Valid]
    {J : Type} [Finite J] (y : J) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    {X : B.R.N}

local notation "S" => T.prod J

private theorem bound (p : (T.prod J).pred X) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (f : Profile T.K)
        (M : (S).pred (A.wire hd))
        (D : (S).pred (A.wire hd ⊗ₒ A.wire he))
        (n : (S).pred (A.wire he)),
        (T.const y).mem n → A.kernel y he f ⊓ n = ⊥ →
        A.Γ y hd (A.kernel y he f) = D →
        dust S M D n (A.Γ y hd p) (A.Γ y he p) ≤ (S).mass X * ash S M D n +
          (ε * rk n + c * gap (A.Γ y he p) (A.hatch y he p f)) := by
  obtain ⟨c, hc, herr⟩ := A.Γ_error y hd p ε hε
  refine ⟨c, hc, ?_⟩
  rintro f M _ n hn hdis rfl
  let k := A.kernel y he f
  let V := A.Γ y he p ⊔ (S).ten.cyl X k
  have H := A.gammaLaws y hd
  have hx : (S).ten.lcyl _ (A.Γ y he p) ≤ A.Γ y hd V := by
    rw [← H.of_const (A.Γ_const y he p)]
    exact H.mono le_sup_left
  have hy : (S).ten.cyl12 X (A.Γ y hd k) ≤ A.Γ y hd V := by
    rw [← H.cyl]
    exact H.mono le_sup_right
  refine (dust_le _ _ _ _ _ _ _ hx hy).trans (add_le_add le_rfl ?_)
  rw [inf_comm ((S).ten.cyl13 _ _), ← H.rect_left hn,
    ← H.of_const ((T.const y).cyl _ hn), ← H.inf]
  refine (herr hn inf_le_left).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc))
  exact residue _ p n k hdis _

omit [GammaAPI] [ActiveAPI] [HaveTiltTrick] [ChargeTensorAPI] in
private theorem tendsto_from_upper {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (h : ∀ i, 0 ≤ f i)
    (h' : ∀ ε : ℝ, 0 < ε → ∃ g : ι → ℝ, Tendsto g l (𝓝 ε) ∧ ∀ᶠ i in l, f i ≤ g i) :
    Tendsto f l (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (h i), ?_⟩
  intro b hb
  obtain ⟨a, ha, hab⟩ := exists_between hb
  obtain ⟨g, hg, hg'⟩ := h' a ha
  filter_upwards [hg', hg.eventually (gt_mem_nhds hab)] with i hi hi' using hi.trans_lt hi'

/-- Peeling estimate. -/
theorem wash (p : (S).pred X)
    (m : ℕ → ℝ)
    (f : ℕ → Profile T.K)
    (M : ℕ → (S).pred (A.wire hd))
    (D : ℕ → (S).pred (A.wire hd ⊗ₒ A.wire he))
    (n : ℕ → (S).pred (A.wire he))
    (hm : ∀ i, 0 < m i)
    (hr : ∀ i, rk (n i) = m i)
    (hn : ∀ i, (T.const y).mem (n i))
    (hdis : ∀ i, A.kernel y he (f i) ⊓ n i = ⊥)
    (hD : ∀ i, A.Γ y hd (A.kernel y he (f i)) = D i)
    (hf : Tendsto f atTop (Profile.thin T.K))
    (hf' : Tendsto (fun i => (f i).mass / m i) atTop (𝓝 1))
    (ha : Tendsto (fun i => ash S (M i) (D i) (n i) / m i) atTop (𝓝 0)) :
    Tendsto (fun i => dust S (M i) (D i) (n i) (A.Γ y hd p) (A.Γ y he p) / m i)
      atTop (𝓝 0) := by
  let l i := gap (A.Γ y he p) (A.hatch y he p (f i)) / m i
  have hl : Tendsto l atTop (𝓝 0) := by
    apply tendsto_from_upper (fun i => div_nonneg (gap_nonneg ..) (hm i).le)
    intro ε hε
    refine ⟨_, by simpa only [one_mul] using hf'.mul_const ε, ?_⟩
    filter_upwards [hf.eventually ((A.gammaLaws y he).leak p hε)] with i hi
    exact (div_le_div_of_nonneg_right hi (hm i).le).trans_eq (by ring)
  apply tendsto_from_upper (fun i => div_nonneg (gap_nonneg ..) (hm i).le)
  intro ε hε
  obtain ⟨c,-,hc⟩ := bound A y hd he p ε hε
  refine ⟨fun i => (S).mass X * (ash S (M i) (D i) (n i) / m i) + (ε + c * l i),
    ?_, Eventually.of_forall fun i => ?_⟩
  · simpa only [mul_zero, add_zero, zero_add] using
      (ha.const_mul ((S).mass X)).add ((hl.const_mul c).const_add ε)
  · refine (div_le_div_of_nonneg_right
      (hc (f i) (M i) (D i) (n i) (hn i) (hdis i) (hD i)) (hm i).le).trans_eq ?_
    rw [hr, add_div, add_div, mul_div_cancel_right₀ _ (hm i).ne']
    simp only [mul_div_assoc, l]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Wash
