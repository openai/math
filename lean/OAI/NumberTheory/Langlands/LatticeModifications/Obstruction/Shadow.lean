module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Receipt
public import OAI.NumberTheory.Langlands.Score.WidthBounds

/-!
# Width accounting at a battery
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open scoped Ac
variable {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D]
    {S : Type} [Finite S] {X : S → D}

/-- Charge RMS from sector shares. -/
lemma rms (Λ : FinLaw S) (hΛ : ⇑Λ = bipro.share X) (u : S → ℝ) :
    Score.chargeRms X u = √(Λ.expect fun s => (u s)^2) := by
  let := Fintype.ofFinite S
  rw [← Real.sqrt_sq (Score.chargeRms_nonneg X u), Score.chargeRms_sq,
    Λ.expect_univ,hΛ,Finset.sum_div]
  simp only [bipro.share, div_mul_eq_mul_div]

section
variable {I : Type} [Fintype I] {F : Score (Sb (bipro X))}

lemma width_sum (hf : F.L2) (w : I → S → ℝ) :
    F.width (∑ i, w i) ≤ ∑ i, F.width (w i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Score.width_add_le hf _ _).trans (add_le_add le_rfl ih)

lemma width_weighted (hf : F.L2) (w : I → S → ℝ) (u : S → ℝ)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hu : ∀ s, r * u s = ∑ i, w i s)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ρ * r * F.width u ≤
      (∑ i, a i * F.width (w i)) +
        2 * Score.chargeRms X (fun s => ∑ i, (ρ - a i) * w i s) * F.nd2 0 := by
  let y := fun s => ∑ i, (ρ-a i)* w i s
  have e : (ρ*r) • u = (∑ i, a i • w i) + y := by
    ext s
    simp only [Pi.smul_apply,Pi.add_apply,Finset.sum_apply,smul_eq_mul,y]
    rw [mul_assoc,hu,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have b := (Score.width_add_le hf (∑ i, a i • w i) y).trans
    (add_le_add (width_sum hf _) (Score.width_le hf y))
  rw [← e] at b
  simpa only [Score.width_smul, abs_of_nonneg (mul_nonneg hρ hr), abs_of_nonneg (ha _)] using b

end

namespace Cell

open CategoryTheory.Langlands

variable {C : Ac.{0}} [Tensor C] [Tensor D] [TensorMeasured D] {f : TFun C D}
variable (c : Cell f)

/-- Score under battery, recast as score on a biproduct. -/
def shadow (T : Score (Sb (c.stage.out ⊗ₒ bipro X))) :
    Score (Sb (bipro fun s => c.stage.out ⊗ₒ X s)) :=
  ((tLeft c.stage.out).biproIso X).score T

lemma shadow_send (F : Score (Sb (bipro X))) :
    c.shadow (c.send F) = (tLeft_scales c.stage.out).biproScore F :=
  ((tLeft_scales c.stage.out).biproScore_eq F).symm

lemma shadow_charge (w : S → ℝ) :
    c.shadow (c.send (Score.charge X w)) = Score.charge _ w := by
  rw [shadow_send,AF.Scales.biproScore_charge]
  rfl

variable {T : Score (Sb (c.stage.out ⊗ₒ bipro X))}

section
omit [TensorMeasured D]

lemma shadow_l2 (ht : T.L2) : (c.shadow T).L2 :=
  ht.mapScore _

lemma shadow_d (T U : Score (Sb (c.stage.out ⊗ₒ bipro X))) :
    (c.shadow T).nd2 (c.shadow U) = T.nd2 U :=
  RankHom.nd2_mapScore _ (by simp) T U

lemma shadow_norm (T : Score (Sb (c.stage.out ⊗ₒ bipro X))) :
    (c.shadow T).nd2 0 = T.nd2 0 :=
  RankHom.nd2_mapScore_zero _ (by simp) T

end

lemma shadow_rms (w : S → ℝ) :
    Score.chargeRms (fun s => c.stage.out ⊗ₒ X s) w = Score.chargeRms X w := by
  rw [Score.chargeRms, ← shadow_charge, shadow_norm]
  exact (pre c.stage.out (bipro X)).nd2_mapScore_zero c.pos _

lemma shadow_width (T : Score (Sb (c.stage.out ⊗ₒ bipro X))) (w : S → ℝ) :
    (c.shadow T).width w =
      -T.npair (c.send (Score.charge X w)) - T.npair (c.send (Score.charge X (-w))) := by
  have p (U) : (c.shadow T).npair (c.shadow U) = T.npair U :=
    RankHom.npair_mapScore _ (by simp) T U
  rw [Score.width, ← shadow_charge, ← shadow_charge, p, p]

lemma shadow_near (ht : T.L2) {F : Score (Sb (bipro X))} (hf : F.L2)
    (w : S → ℝ) :
    F.width w - (c.shadow T).width w ≤
      2 * Score.chargeRms X w * T.nd2 (c.send F) := by
  have l := (abs_le.mp (Score.abs_width_sub_le
    (c.shadow_l2 (hf.mapScore (pre _ _))) (c.shadow_l2 ht) w)).2
  change (c.shadow (c.send F)).width w - _ ≤ _ at l
  rw [shadow_rms, shadow_d, Score.nd2_comm, shadow_send,
    AF.Scales.width_biproScore _ F c.pos] at l
  exact l

lemma cost {I K L : Type} [Fintype I] [Fintype K]
    {q : Params} (hq : q.Valid) {t : Stats L} (ht : t.Good q)
    (l : I × K → L)
    {Λ : FinLaw S} (hΛ : ⇑Λ = bipro.share X)
    (w : I → S → ℝ) (u : S → ℝ)
    (hu : ∀ s, √q.R * u s = ∑ i, w i s)
    (small : Score.chargeRms X u ≤ q.H)
    {F : Score (Sb (bipro X))} (hf : F.L2) (v : T.L2)
    {d n : ℝ} (near : T.nd2 (c.send F) ≤ d) (norm : T.nd2 0 ≤ n) :
    q.H ^ 6 * √q.R * (F.width u - 2 * q.H * d) ≤
      (∑ i, t.A (fun k => l (i,k)) * (c.shadow T).width (w i)) +
      2 * t.mismatch q Λ w l * n := by
  have pos : 0 ≤ t.rate q := le_trans (by positivity) ht.signal
  have e := width_weighted (c.shadow_l2 v) w u (Real.sqrt_nonneg _) pos hu
    (fun i => ht.A_nonneg (fun k => l (i,k)))
  rw [shadow_rms, rms Λ hΛ,shadow_norm] at e
  apply le_trans (b := t.rate q * √q.R * (c.shadow T).width u)
  · apply mul_le_mul_of_nonneg
    · exact mul_le_mul_of_nonneg_right ht.signal (Real.sqrt_nonneg _)
    · rw [sub_le_comm]
      exact (c.shadow_near v hf u).trans
        (mul_le_mul (by gcongr) near (T.nd2_nonneg _) (mul_nonneg (by norm_num) hq.H_pos.le))
    · positivity
    · exact Score.width_nonneg (c.shadow_l2 v) _
  · exact e.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left norm (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))))

end Cell
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
