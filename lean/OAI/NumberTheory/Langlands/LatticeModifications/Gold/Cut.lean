module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Stress
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Royal
import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Ray
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Law.Draw
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Cash

/-! # Positive-clip budget over the joint denominator -/

@[expose] public section

noncomputable section
open Set Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Duty

open Pane

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
  {M L R N : Λ} {w w₀ : ℝ}

omit [BT Λ] in
private lemma gap_split (lr : L ≤ R) (K : Λ) :
    gap R (K ⊔ L) = gap R K - gap L K := by
  rw [gap_eq, gap_eq, gap_eq, sup_comm K L, ← sup_assoc,
    sup_eq_left.mpr lr]
  ring

/-- The length covered by L in the positive clip against peak N
is charged against the w budget; what is left suffices to account
for all of R, modulo L, even against the slit. -/
lemma clip_budget {K : ℝ → Λ} (s : Slit M K)
    (lr : L ≤ R) (rm : R ≤ M) (floor : shift M (-w) ≤ L)
    (capture : ∀ v, K v ≤ N ⊔ shift M (-v))
    (w₀' : 0 ≤ w₀) (hw : 0 ≤ w) :
    gap R (K w₀ ⊔ L) ≤ w * size M K - gap L (N ⊔ shift R (-w)) := by
  let v := w₀ + (w+w)
  have wv : w+w ≤ v := le_add_of_nonneg_left w₀'
  have wv' : w ≤ v := (le_add_of_nonneg_right hw).trans wv
  have kv : K v ≤ K w₀ := s.anti w₀' (le_add_of_nonneg_right (add_nonneg hw hw))
  let C := K v ⊔ shift R (-w)
  have cost : gap R C ≤ w * size M K := by
    rw [gap_split (shift_le _ (neg_nonpos.mpr hw)), sub_le_iff_le_add']
    rw [← s.linear hw, ← s.short hw wv']
    exact gap_le_after_clip rm (s.le (hw.trans wv')) hw

  have le : C ⊔ L ≤ K w₀ ⊔ L :=
    sup_le (sup_le (le_sup_of_le_left kv)
      (le_sup_of_le_right ((shift_mono_left _ rm).trans floor))) le_sup_right
  refine (gap_anti_right le _).trans ?_
  rw [gap_split lr]
  refine sub_le_sub cost (gap_anti_right ?_ _)
  refine sup_le ((capture v).trans (sup_le_sup le_rfl ?_)) le_sup_right
  refine le_trans ?_ (shift_mono_left _ (floor.trans lr))
  beta_reduce
  rw [shift_shift, ← neg_add]
  exact shift_mono_right _ (neg_le_neg wv)

variable [RankCC Λ] {S A : Type*} [GeneralizedBooleanAlgebra A]
  {D : Duty S A Λ} {f g : S → ℝ} {Ns : A → ℝ → ℝ → Λ}
  {μ : A → ℝ} {b : Pane.Law} {a cap : ℝ} {Ω : A}

lemma cut_exchange
    (law : D.Law) (h : D.Royal (fun _ => 0) M Ns μ b)
    (k : D.Eligible f μ b) (hg : Flat g) (fM : D.pay f ≤ M) (gM : D.pay g ≤ M)
    (ha : b.ok a) (ap : 0 < a) (offers : ∀ c ≤ Ω, Offers D f g c a cap)
    (hw₀ : 0 ≤ w₀) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ c in Mask.tiny, c ≤ Ω →
      gap (D.pay g) (slit M (Ns c) a w₀ ⊔ D.pay f) ≤ μ c * ε := by
  obtain ⟨L,Ns',k⟩ := k
  obtain rfl := k.root

  obtain ⟨w,hw,floor⟩ : ∃ w > 0, shift M (-w) ≤ D.pay f := by
    obtain ⟨u,le⟩ := law.comparable h.flat k.flat
    rw [h.root] at le
    exact ⟨max u 1, zero_lt_one.trans_le (le_max_right ..),
      le_shift_iff.mp (le.trans (shift_mono_right _ (le_max_left ..)))⟩
  let r := w * b.B a - ε
  obtain ⟨j,jp,ja,high⟩ := b.approach ha ap
    (show r/w < b.B a from (div_lt_iff₀' hw).mpr (sub_lt_self _ he))
  have hj : b.ok j := ⟨jp.le,ja.le.trans ha.2⟩
  obtain ⟨t,tp,-,rays⟩ := (k.view.short_ray hj hw ((div_lt_iff₀' hw).mp high)).exists
  obtain ⟨T,deep,room⟩ :=
    ((eventually_gt_atTop (max t cap)).and (eventually_ge_atTop ((w+cap)/(a-j)))).exists
  have Tp := (lt_max_of_lt_left tp).trans deep
  let R := D.pay g ⊔ D.pay f
  filter_upwards [rays] with c ray
  intro cΩ
  let Z := Ns c a T ⊔ shift R (-w)
  have cut : μ c * r ≤ gap (D.pay f) Z := by
    apply ray
    rw [← k.atStep c hj jp tp]
    apply Stress.pays (j := j) (w := w) (T := T) _ (offers c cΩ)
    exact ⟨law,k.flat,hg,⟨jp.le,ja.le⟩,tp,deep,
      (div_le_iff₀' (sub_pos.mpr ja)).mp room, inf_le_left,
      by rw [h.atStep c ha ap Tp]; exact inf_le_right⟩
  refine (gap_mono_left (show D.pay g ≤ R from le_sup_left) _).trans ?_
  refine (clip_budget ((h.view.reach c).isSlit ha.1) le_sup_right
    (sup_le gM fM) floor (fun v => Reach.slit_le M (Ns c) a v Tp.le) hw₀ hw.le).trans ?_
  refine (sub_le_sub
    (mul_le_mul_of_nonneg_left ((h.view.fence c).bound ha) hw.le) cut).trans_eq ?_
  dsimp [r]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
