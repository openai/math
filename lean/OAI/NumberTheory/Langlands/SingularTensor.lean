module

public import OAI.NumberTheory.Langlands.SingularRaw
public import OAI.NumberTheory.Langlands.BFTensor
import OAI.MeasureTheory.Langlands.ProductOrZero
public import OAI.Probability.Langlands.Call
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.CategoryTheory.Langlands.TailTensorExact
import OAI.NumberTheory.Langlands.CoreBasic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Convolution and amplification for local singular laws
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands MeasureTheory.Langlands Probability.Langlands

open _root_.MeasureTheory Set
open Filter

open scoped Ac

namespace SingWindow

open Depths

variable {C : Ac} [Abel C] {X Y Z W U : C}

lemma ker_tensor_epi [SemTensor C] [TensorRightExact C]
    {p : Mor X Y} {q : Mor Z W} (hp : p.Epic) (hq : q.Epic) :
    (p ⊗ₐ q).ker = (p ▷ₐ Z).ker ⊔ (X ◁ₐ q).ker := by
  have k (T : C) : (p ▷ₐ T).ker = (p.ker.incl ▷ₐ T).range :=
    (tRight_rightExact T p.exact_ker hp).1.range.symm
  have h : (X ◁ₐ q).push (p ▷ₐ Z).ker = (p ▷ₐ W).ker := by
    rw [k, k, ← Mor.range_seq, wr_seq_wl, ← wl_seq_wr]
    exact ((tLeft_rightExact _).map_epic hq).range_seq _
  rw [← wl_seq_wr, Mor.ker_seq, ← h, Mor.pull_push]

section Depth

variable [Depths C] (ℓ : Length C ℝ)

private lemma h_epi {p : Mor X Y} (hp : p.Epic) (t : ℝ) :
    ℓ.h Y t = ℓ X - ℓ.sb (D t X ⊔ p.ker) := by
  have he := hp.seq (D t Y).proj_epic
  have h := ℓ.ker_add_rk (p ≫ₐ (D t Y).proj)
  rw [ℓ.rk_epic he, Mor.ker_seq, Sb.ker_proj] at h
  have hk : p.pull (D t Y) = D t X ⊔ p.ker := by rw [← push_D t hp, Mor.pull_push]
  rw [hk] at h
  exact eq_sub_of_add_eq' h

lemma intersection [ℓ.DepthBounded] {p : Mor X Y} {q : Mor X Z} {r : Mor X W} {s : Mor X U}
    (hp : p.Epic) (hq : q.Epic) (hr : r.Epic) (hs : s.Epic)
    (h : r.ker ≤ p.ker ⊓ q.ker) (k : s.ker ≤ p.ker ⊔ q.ker) :
    ℓ.profile Y 0 + ℓ.profile Z 0 ≤ ℓ.profile W 0 + ℓ.profile U 0 := by
  rw [← ℓ.profile_bip, ← ℓ.profile_bip]
  refine ℓ.profile_zero_mono fun t _ => ?_
  rw [ℓ.h_bip, ℓ.h_bip, h_epi _ hp, h_epi _ hq, h_epi _ hr, h_epi _ hs]
  have h1 : D t X ⊔ r.ker ≤ (D t X ⊔ p.ker) ⊓ (D t X ⊔ q.ker) :=
    le_inf (sup_le_sup le_rfl (h.trans inf_le_left)) (sup_le_sup le_rfl (h.trans inf_le_right))
  have h2 : D t X ⊔ s.ker ≤ (D t X ⊔ p.ker) ⊔ (D t X ⊔ q.ker) :=
    sup_le (le_sup_left.trans le_sup_left) (k.trans (sup_le_sup le_sup_right le_sup_right))
  linarith [ℓ.sb_mono h1, ℓ.sb_mono h2, ℓ.modular (D t X ⊔ p.ker) (D t X ⊔ q.ker)]

end Depth

variable [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  (e : Eval C)

lemma row (f : Mor X Y) (g : Mor Z (Y ⊗ₒ Y)) {l : Mor (X ⊗ₒ Y) Z} {r : Mor (Y ⊗ₒ X) Z}
    (hl : l ≫ₐ g = f ▷ₐ Y) (hr : r ≫ₐ g = Y ◁ₐ f) (t) :
    (evlen e).profile g.range.quot t ≤ ((evlen e).profile f.range.quot t) ^ 2 := by
  let p := f.range.proj
  have hp : p.Epic := f.range.proj_epic
  have h : (p ⊗ₐ p).ker ≤ g.range.proj.ker := by
    rw [ker_tensor_epi hp hp, Sb.ker_proj]
    apply sup_le
    · have ex : (f ▷ₐ Y).range = (p ▷ₐ Y).ker :=
        (tRight_rightExact Y f.exact_range hp).1.range
      rw [← ex, ← hl]; exact Mor.range_seq_le ..
    · have ex : (Y ◁ₐ f).range = (Y ◁ₐ p).ker :=
        (tLeft_rightExact Y f.exact_range hp).1.range
      rw [← ex, ← hr]; exact Mor.range_seq_le ..
  have hek : ((hp.tensor hp).desc _ h).Epic := by
    apply Mor.Epic.of_seq (f := p ⊗ₐ p)
    rw [Mor.Epic.seq_desc]; exact Sb.proj_epic _
  rw [sq, ← profile_tensor]
  exact (evlen e).profile_epic hek t

lemma col (A : FB C) {d} (hy : Killed d Y)
    (f : Mor (win d A) Y) (g : Mor (win d A ⊗ₒ win d A) Z)
    {l : Mor Z (Y ⊗ₒ win d A)} {r : Mor Z (win d A ⊗ₒ Y)}
    (hl : g ≫ₐ l = f ▷ₐ win d A) (hr : g ≫ₐ r = win d A ◁ₐ f) :
    (evlen e).profile (win d A) 0 ^ 2 - (evlen e).profile g.range.obj 0 ≤
      ((evlen e).profile (win d A) 0 - (evlen e).profile f.range.obj 0) ^ 2 := by
  have hp : (f.factor ▷ₐ win d A).Epic := (tRight_rightExact _).map_epic f.factor_epic
  have hq : (win d A ◁ₐ f.factor).Epic := (tLeft_rightExact _).map_epic f.factor_epic
  have h : g.factor.ker ≤ (f.factor ▷ₐ win d A).ker ⊓ (win d A ◁ₐ f.factor).ker := by
    rw [Mor.ker_factor]
    apply le_inf
    · rw [← (monic_tensor_win A hy f.range.incl_monic).ker_seq, tMap_seq_tMap, Mor.factor_incl,
        Mor.aid_seq, ← hl, Mor.ker_seq]
      exact g.ker_le_pull _
    · rw [← (monic_win_tensor A hy f.range.incl_monic).ker_seq, tMap_seq_tMap, Mor.factor_incl,
        Mor.aid_seq, ← hr, Mor.ker_seq]
      exact g.ker_le_pull _
  have h' := intersection (evlen e) hp hq g.factor_epic (f.factor_epic.tensor f.factor_epic)
    h (ker_tensor_epi f.factor_epic f.factor_epic).le
  simp only [profile_tensor] at h'
  linarith

lemma tensor (B : FB C) {d} (hw : Killed d W) (f : Mor X (win d B)) (g : Mor Z W) :
    (evlen e).rk (f ⊗ₐ g) =
      evlen e (win d B ⊗ₒ g.range.obj) - evlen e (f.range.quot ⊗ₒ g.range.obj) := by
  have h : (X ◁ₐ g.factor).Epic := (tLeft_rightExact _).map_epic g.factor_epic
  obtain ⟨ex, hp⟩ : ExactA (f ▷ₐ g.range.obj) (f.range.proj ▷ₐ g.range.obj) ∧
      (f.range.proj ▷ₐ g.range.obj).Epic :=
    tRight_rightExact _ f.exact_range f.range.proj_epic
  have eq := (evlen e).rk_add ex
  rw [(evlen e).rk_epic hp] at eq
  have eg : f ⊗ₐ g = X ◁ₐ g.factor ≫ₐ f ▷ₐ g.range.obj ≫ₐ win d B ◁ₐ g.range.incl := by
    rw [wr_seq_wl, tMap_seq_tMap, Mor.aid_seq, Mor.factor_incl]
  rw [eg, Length.rk_epic_seq _ h, Length.rk_seq_monic _ _ (monic_win_tensor B hw g.range.incl_monic)]
  exact eq_sub_of_add_eq eq

end SingWindow

namespace SingMeasure
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b d : ℝ}

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private lemma ceiling_ae (ha : μ (Ioi a) = 0) (hb : ν (Ioi b) = 0) :
    ∀ᵐ p ∂prodOrZero μ ν, p.1 ≤ a ∧ p.2 ≤ b := by
  have hx : ∀ᵐ x ∂μ, x ≤ a := by simpa [ae_iff] using! ha
  have hy : ∀ᵐ y ∂ν, y ≤ b := by simpa [ae_iff] using! hb
  apply ae_prodOrZero (by measurability)
  exact hx.mono fun _ h₁ ↦ hy.mono fun _ h₂ ↦ ⟨h₁, h₂⟩

private lemma call_conv (ha : μ (Ioi a) = 0) (hb : ν (Ioi b) = 0) (hd : 0 ≤ d) :
    callPayoff (μ ∗ ν) (a+b-d) =
      ∫ t in (0:ℝ)..d, μ.real (Ici (a-t)) * ν.real (Ioi (b-d+t)) := by
  let k (p : ℝ × ℝ) (t : ℝ) : ℝ := (Ici (a-t) ×ˢ Ioi (b-d+t)).indicator 1 p
  have hi : Integrable (Function.uncurry k)
      ((μ.prod ν).prod (volume.restrict (Ico 0 d))) := by
    let s := {p : (ℝ × ℝ) × ℝ | a-p.2 ≤ p.1.1} ∩ {p | b-d+p.2 < p.1.2}
    have hs : MeasurableSet s := (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))
    change Integrable (s.indicator 1) _
    exact (integrable_const (1 : ℝ)).indicator hs
  have hx : (fun p : ℝ × ℝ => max (p.1 + p.2 - (a+b-d)) 0)
      =ᵐ[μ.prod ν] fun p => ∫ t in Ico 0 d, k p t := by
    have hc := ceiling_ae ha hb
    rw [prodOrZero_eq_prod] at hc
    filter_upwards [hc] with p hp
    have h : k p = (Ico (a-p.1) (p.2-(b-d))).indicator 1 := by
      ext t
      simp [k, indicator, add_comm p.1 t, lt_sub_iff_add_lt']
    have hs : Ico (a-p.1) (p.2-(b-d)) ⊆ Ico 0 d :=
      Ico_subset_Ico (sub_nonneg.mpr hp.1) (by linarith [hp.2])
    rw [h, integral_indicator_one measurableSet_Ico, measureReal_def,
      Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hs, Real.volume_Ico,
      ENNReal.toReal_ofReal']
    congr 1
    ring
  rw [callPayoff, Measure.conv, integral_map (by fun_prop) (by fun_prop), integral_congr_ae hx,
    integral_integral_swap hi, intervalIntegral.integral_of_le hd,
    ← integral_Ico_eq_integral_Ioc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp [k]
  rw [integral_indicator_one (measurableSet_Ici.prod measurableSet_Ioi)]
  simp [measureReal_def, Measure.prod_prod]

end SingMeasure

open scoped Ac

namespace BF
open Depths

variable {C : Ac} [Abel C] [TauDepth C]
  {A B D E : FB C} {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

section Profile
variable {ℓ : Length C ℝ} [ℓ.DepthBounded] {f : Mor (bd C A) (bd C B)}

public lemma profile_image (h : CallSecants μ (rawCall ℓ f))
    {a} (hf : Bound f a) (d : ℝ) {t} (ht : 0 ≤ t) :
    ℓ.profile ((win d).map hf.lift).range.obj t = μ.real (Ioi (a-d+t)) := by
  have e {x} (hx : 0 ≤ x) := h_image ℓ _ hf.bd_lift (a-d) hx
  rw [sub_sub_cancel] at e
  have hw : HasDerivWithinAt (fun x => a-d+x) 1 (Ioi t) t :=
    (hasDerivWithinAt_id ..).const_add _
  have hw := ((h.right _).comp t hw (fun _ hx => add_lt_add_right (mem_Ioi.mp hx) (a-d))).const_sub
    (rawCall ℓ f (a-d))
  rw [mul_one, neg_neg] at hw
  exact (uniqueDiffWithinAt_Ioi t).eq_deriv _
    ((ℓ.hasDerivWithinAt_h _ ht).mono Ioi_subset_Ici_self)
    (hw.congr (fun _ hx => e (ht.trans (le_of_lt hx))) (e ht))

public lemma profile_coker (h : CallSecants μ (rawCall ℓ f))
    {a} (hf : Bound f a) {d t} (ht : 0 ≤ t) (hd : t < d) :
    ℓ.profile ((win d).map hf.lift).range.quot t =
      ℓ (win 1 B) - μ.real (Ici (a-t)) := by
  have h₁ : HasDerivWithinAt (fun x => a-x) (-1) (Ioi t) t :=
    (hasDerivWithinAt_id ..).const_sub _
  have h₂ : HasDerivWithinAt (fun x => x * ℓ (win 1 B)) _ (Ioi t) t :=
    (hasDerivWithinAt_id t (Ioi t)).mul_const _
  have hw := h₂.sub ((h.left _).comp t h₁ (fun _ hx => sub_lt_sub_left (mem_Ioi.mp hx) a))
  rw [one_mul, neg_mul_neg, mul_one] at hw
  refine (uniqueDiffWithinAt_Ioi t).eq_deriv _
    ((ℓ.hasDerivWithinAt_h _ ht).mono Ioi_subset_Ici_self)
    (hw.congr_of_eventuallyEq ?_ (h_coker _ _ hf.bd_lift ht hd.le))
  filter_upwards [Ioc_mem_nhdsGT hd] with x hx
  exact h_coker _ _ hf.bd_lift (ht.trans hx.1.le) hx.2

end Profile

variable [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] {e : Eval C}
  {f : Mor (bd C A) (bd C B)}

omit [SemTensor C] [TailTensor C] in
private lemma len_repr {X : C} {d} (hd : 0 ≤ d) (h : Killed d X) :
    evlen e X = ∫ t in (0:ℝ)..d, (evlen e).profile X t := by
  rw [Length.integral_profile_zero (evlen e) _ hd, Length.h_killed _ h]

public lemma rawCall_tensor {g : Mor (bd C D) (bd C E)}
    (h : CallSecants μ (rawCall (evlen e) f))
    (k : CallSecants ν (rawCall (evlen e) g))
    (hu : ∀ ⦃a⦄, Bound f a → μ (Ioi a) = 0)
    (ku : ∀ ⦃b⦄, Bound g b → ν (Ioi b) = 0)
    (t : ℝ) :
    rawCall (A := A ⊗ₒ D) (B := B ⊗ₒ E) (evlen e) (f ⊗ₐ g) t = callPayoff (μ ∗ ν) t := by
  obtain ⟨a, ha⟩ := exists_bound f
  obtain ⟨b, hs, hb⟩ := exists_bound_ge g (t-a)
  have eq : (bd C).map (ha.lift ⊗ₐ hb.lift) =
      (f ⊗ₐ g) ≫ₐ (tauIso (a+b) (bd C B ⊗ₒ bd C E)).hom := by
    rw [bd_tensor, ha.bd_lift, hb.bd_lift, tauIso_tensor, tMap_seq_tMap]
  rw [raw_window _ _ _ _ eq, FB.win_tensor_map, SingWindow.tensor _ B (killed_win _ E)]
  let d := a+b-t
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hk := (killed_win d E).sub (((win d).map hb.lift).range)
  conv_rhs => rw [show t = a+b-d from (sub_sub_cancel _ _).symm,
      SingMeasure.call_conv (hu ha) (ku hb) hd]
  rw [len_repr hd (hk.tensor_left _), len_repr hd (hk.tensor_left _),
    ← intervalIntegral.integral_sub (Length.intervalIntegrable_profile (evlen e) ..)
      (Length.intervalIntegrable_profile (evlen e) ..)]
  simp only [intervalIntegral.integral_of_le hd, ← integral_Ico_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
  rw [profile_tensor, profile_tensor, profile_coker h ha hx.1 hx.2,
    profile_image k hb d hx.1, Length.profile_win, ite_eq_left (by rw [max_eq_left hx.1]; exact hx.2)]
  ring

private lemma right {b} (h : Bound f b) (D : FB C) :
    (bd C).map (h.lift ▷ₐ D) = (f ▷ₐ bd C D) ≫ₐ (tauIso b (bd C B ⊗ₒ bd C D)).hom := by
  have ht := tauIso_tensor b 0 (bd C B) (bd C D)
  rw [add_zero, tauIso_zero, IsoA.refl_hom] at ht
  rw [bd_tensor, h.bd_lift, AF.map_aid, ht, tMap_seq_tMap, Mor.aid_seq]

private lemma left {b} (h : Bound f b) (D : FB C) :
    (bd C).map (D ◁ₐ h.lift) = (bd C D ◁ₐ f) ≫ₐ (tauIso b (bd C D ⊗ₒ bd C B)).hom := by
  have ht := tauIso_tensor 0 b (bd C D) (bd C B)
  rw [zero_add, tauIso_zero, IsoA.refl_hom] at ht
  rw [bd_tensor, h.bd_lift, AF.map_aid, ht, tMap_seq_tMap, Mor.aid_seq]

omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] in
private lemma common (f : Mor (bd C A) (bd C B)) (g : Mor (bd C D) (bd C E)) (s : ℝ) :
    ∃ t, 0 < t ∧ Bound f (s+t) ∧ Bound g (s+t) := by
  obtain ⟨a, ha, hf⟩ := exists_bound_ge f (s+1)
  obtain ⟨b, hb, hg⟩ := exists_bound_ge g a
  refine ⟨b-s, by linarith, ?_⟩
  rw [add_sub_cancel]
  exact ⟨hf.mono hb,hg⟩

public lemma rawCall_col {g : Mor (bd C (A ⊗ₒ A)) (bd C D)}
    {l : Mor D (B ⊗ₒ A)} {r : Mor D (A ⊗ₒ B)}
    (h : CallSecants μ (rawCall (evlen e) f))
    (k : CallSecants ν (rawCall (evlen e) g))
    (hl : g ≫ₐ (bd C).map l = f ▷ₐ bd C A)
    (hr : g ≫ₐ (bd C).map r = bd C A ◁ₐ f) (s : ℝ) :
    evlen e (win 1 A) ^ 2 - ν.real (Ioi s) ≤ (evlen e (win 1 A) - μ.real (Ioi s)) ^ 2 := by
  obtain ⟨d, hd, hf, hg⟩ := common f g s
  have el : hg.lift ≫ₐ l = hf.lift ▷ₐ A := by
    apply bd_faithful
    rw [AF.map_seq, right, hg.bd_lift, Mor.seq_assoc, tauIso_nat, ← Mor.seq_assoc, hl]
    rfl
  have er : hg.lift ≫ₐ r = A ◁ₐ hf.lift := by
    apply bd_faithful
    rw [AF.map_seq, left, hg.bd_lift, Mor.seq_assoc, tauIso_nat, ← Mor.seq_assoc, hr]
    rfl
  apply_fun (win d).map at el er
  rw [AF.map_seq, FB.win_tensor_map, AF.map_aid] at el er
  have hx := SingWindow.col e A (killed_win d B) _ _ el er
  rwa [profile_image h hf d le_rfl, profile_image k hg d le_rfl, Length.profile_win,
    max_self, ite_eq_left hd, add_sub_cancel_right, add_zero] at hx

public lemma rawCall_row {g : Mor (bd C D) (bd C (B ⊗ₒ B))}
    {l : Mor (A ⊗ₒ B) D} {r : Mor (B ⊗ₒ A) D}
    (h : CallSecants μ (rawCall (evlen e) f))
    (k : CallSecants ν (rawCall (evlen e) g))
    (hl : (bd C).map l ≫ₐ g = f ▷ₐ bd C B)
    (hr : (bd C).map r ≫ₐ g = bd C B ◁ₐ f) (s : ℝ) :
    evlen e (win 1 B) ^ 2 - ν.real (Ioi s) ≤ (evlen e (win 1 B) - μ.real (Ioi s)) ^ 2 := by
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (tendsto_real_Ici_right ν s))
    ((tendsto_const_nhds.sub (tendsto_real_Ici_right μ s)).pow 2) (fun s => ?_)
  obtain ⟨t, ht, hf, hg⟩ := common f g s
  obtain ⟨d, hd⟩ := exists_gt t
  have el : l ≫ₐ hg.lift = hf.lift ▷ₐ B := by
    apply bd_faithful
    rw [AF.map_seq, right, hg.bd_lift, ← Mor.seq_assoc, hl]
    rfl
  have er : r ≫ₐ hg.lift = B ◁ₐ hf.lift := by
    apply bd_faithful
    rw [AF.map_seq, left, hg.bd_lift, ← Mor.seq_assoc, hr]
    rfl
  apply_fun (win d).map at el er
  rw [AF.map_seq, FB.win_tensor_map, AF.map_aid] at el er
  have hx := SingWindow.row e _ _ el er t
  rwa [profile_coker h hf ht.le hd, profile_coker k hg ht.le hd, FB.win_tensor,
    evlen_win_tensor _ _ (killed_win _ _), ← sq, add_sub_cancel_right] at hx

end BF
end OAI.NumberTheory.Langlands
