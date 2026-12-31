module

public import OAI.NumberTheory.Langlands.Separation.ChainGust
public import OAI.NumberTheory.Langlands.GaussianClip
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap
import OAI.NumberTheory.Langlands.Score.NormalizedD1

/-!
# Slot width inequality ready for passage to a limit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Separation

open ArrayLens Score GaussianRows Filter
open scoped _root_.Topology

def GustOK (n : ℕ) (T s a b ε : ℝ) : Prop :=
  √n * (windK * s - (1+8*windK)*ε) ≤
    n * (2*T*a + 2*(clipK 7 / T^7)*b + 2*ε)

def gustC := 2 * (1 + clipK 7) / windK

private theorem hk : 0 ≤ clipK 7 := Real.sqrt_nonneg _

theorem gustC_nonneg : 0 ≤ gustC :=
  div_nonneg (by have := hk; positivity) windK_pos.le

variable {n : ℕ} {T s a b : ℝ}

private theorem gust_bound_aux (hn : 0 < n) (hT : 0 < T) (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : GustOK n T s a b 0) :
    s ≤ gustC * √n * (T*a + 1/T^7) := by
  unfold GustOK at h
  simp only [mul_zero, sub_zero, add_zero] at h
  have := windK_pos
  apply le_of_mul_le_mul_left _ (show 0 < √n * windK by positivity)
  rw [mul_assoc]
  refine h.trans ?_
  have := hk
  calc
    _ ≤ n * (2*T*a + 2*(clipK 7 / T^7)*1) := by gcongr
    _ ≤ n * (2*(1+clipK 7)*(T*a + 1/T^7)) := by
      gcongr _ * ?_
      simp only [div_eq_mul_inv]
      linarith [show 0 ≤ clipK 7 * T * a by positivity, show 0 ≤ (T^7)⁻¹ by positivity]
    _ = _ := by
      conv_lhs => rw [← Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)]
      unfold gustC
      field_simp

theorem gust_bound {I : Type*} {f : Filter I} [f.NeBot]
    {S A B : I → ℝ} (hn : 0 < n) (hT : 0 < T) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hs : Tendsto S f (𝓝 s)) (hA : Tendsto A f (𝓝 a)) (hB : Tendsto B f (𝓝 b))
    (h : ∀ ε > 0, ∀ᶠ i in f, GustOK n T (S i) (A i) (B i) ε) :
    s ≤ gustC * √n * (T*a + 1/T^7) := by
  apply gust_bound_aux hn hT ha hb
  have h' (ε : ℝ) (he : 0 < ε) : GustOK n T s a b ε :=
    le_of_tendsto_of_tendsto (((hs.const_mul _).sub_const _).const_mul _)
      ((((hA.const_mul _).add (hB.const_mul _)).add_const _).const_mul _) (h ε he)
  have t : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact le_of_tendsto_of_tendsto (((t.const_mul _).const_sub _).const_mul _)
    (((t.const_mul _).const_add _).const_mul _)
    (eventually_mem_nhdsWithin.mono h')

def gustChecks (L n : ℕ) : Finset (Gate L n) :=
  if h : 8 ≤ L ∧ 0 < n then
    letI : NeZero n := ⟨h.2.ne'⟩
    windTests (Equiv.refl _) h.1
  else ∅

theorem gustChecks_card (L n) : (gustChecks L n).card ≤ 2 := by
  unfold gustChecks
  split
  next h =>
    let : NeZero n := ⟨h.2.ne'⟩
    exact card_windTests ..
  simp

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
  {L : ℕ}

theorem switch1_words (F : WordScore L n E) :
    (place (Fin.natAddEmb n) F).nd1 (place (Fin.castAddEmb n) F) = F.switch1 := by
  rw [place, place, places_natAdd, places_castAdd]
  let p := ofEquiv (wordsAdd L n n).symm
  have h : split ((wordsAdd L n n).trans (Equiv.prodComm ..)) =
      (left _ _).trans p := rfl
  rw [h, flag_trans, split, flag_trans, flag_right, flag_left]
  exact (Sb.tileHom E p.cut).nd1_mapScore (by simp) ..

variable [QLinear C] {ε : ℝ}

theorem gustOK (hT : 0 < T) (hL : 8 ≤ L) {F : WordScore L (n+1) E}
    {H : WordScore L n E} (hf : F.L2) (hh : H.L2)
    (hm : ∀ g ∈ gustChecks L (n+1), F.moved2 g ≤ ε)
    (hs : ∀ p : Equiv.Perm (Fin (n+1)), F.nd2 (place p.toEmbedding F) ≤ ε) :
    GustOK (n+1) T
      ((place (Fin.natAddEmb (n+1)) F).nd1 (place (Fin.castAddEmb (n+1)) F))
      (F.nd1 (place (Fin.castAddEmb 1) H))
      (F.nd2 (place (Fin.castAddEmb 1) H)) ε := by
  rw [switch1_words]
  rw [gustChecks, dite_eq_left ⟨hL, Nat.succ_pos n⟩] at hm
  have low := wind_switch (Equiv.refl _) hL hf hm
  rw [Fintype.card_fin] at low
  have hv (j : Fin (n+1)) (x) : (gust L j).var x = 1 := var_fresh _
  let e : Fin n ↪ Fin (n+1) := Fin.castAddEmb 1
  let i := Fin.last n
  have hi : i ∉ Set.range e := by
    rintro ⟨l,h⟩
    exact l.isLt.ne (congrArg Fin.val h)
  have edge := (abs_le.mp (abs_sub_gwidth_tail_k 7 hf (l2_place e hh) _ (hv i) hT)).2
  rw [gust_place_zero hh e hi, sub_zero] at edge
  have hg (j : Fin (n+1)) :
      F.gwidth (gust L j) ≤ F.gwidth (gust L i) + 2*ε := by
    let p := Equiv.swap i j
    have h := (abs_le.mp (abs_sub_gwidth hf (l2_place p.toEmbedding hf) (gust L j)
      (by norm_num : (0:ℝ) ≤ 1) (fun x => by simp [hv]))).2
    have g := gust_place F p.toEmbedding i
    rw [show p.toEmbedding i = j from Equiv.swap_apply_left ..] at g
    rw [g] at h
    linarith [hs p]
  refine low.trans ?_
  calc
    _ ≤ ∑ j : Fin (n+1), F.gwidth (gust L j) := wind_le_sum hf id
    _ ≤ ∑ _j : Fin (n+1), (F.gwidth (gust L i) + 2*ε) :=
      Finset.sum_le_sum fun j _ => hg j
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add edge le_rfl) (by positivity)

end OAI.NumberTheory.Langlands.Separation
