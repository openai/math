module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.TapAPI
public import OAI.NumberTheory.Langlands.EN.Metric

import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank.TapPost
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Hear
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Shade

/-!
# Tap and fragment calculus

Completes the `TapAPI`. Fragment insertion is an instance of finite
witnessing for the splice with complementary screens.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank

open EN Filter Analysis.Langlands.Square

variable [EmMetricTheorem] (B : Bank) [B.OK]

private lemma listen_screen (A : AL)
    {s : Cut} (hs : MeasurableSet s) {h} (hh : 0 ≤ h) :
    listen (B.screen A s h) (B.screen A sᶜ h) (AddMonoidHom.id A) =
      Em.c B.geo A 0 := by
  rw [listen_id,screen,screen, ← shade_inf _ _ (reg_patch hs _) (reg_patch hs.compl _)]
  have e : patch s h ⊓ patch sᶜ h = fun _ => 0 := by
    ext x
    by_cases hx : x ∈ s <;> simp [patch,hx,hh]
  rw [e,shade_const]

variable [FiniteAPI B.geo]

private lemma split {s : Cut} (hs : MeasurableSet s) {m : Model B}
    {A : AL} {f : Ω → A} (h : m.Read (Em.c B.geo A 0) f) :
    ∃ g : Ω → A, m.Clear sᶜ g ∧ m.Clear s (fun ω => f ω - g ω) := by
  let r (a : NNReal) := B.screen A s a
  let t (a : NNReal) := B.screen A sᶜ a
  have hd : Monotone (fun a => (r a,t a)) :=
    fun _ _ e => ⟨B.screen_mono _ hs e,B.screen_mono _ hs.compl e⟩
  have hl (a) : m.Read (listen (r a) (t a) (AddMonoidHom.id A)) f := by
    unfold r t
    rw [listen_screen B A hs a.coe_nonneg]
    exact h
  obtain ⟨g,hg⟩ := Model.splits r t _ hd.directed_le hl
  exact ⟨g,fun _ ha => (hg ⟨_,ha⟩).2, fun _ ha => (hg ⟨_,ha⟩).1⟩

public theorem tapProof : TapAPI B where
  sees_tap hp _ _ _ _ h := post_tap B hp h
  read_sup hp hq _ _ _ h k := by
    rw [shade_sup _ _ hp hq]
    exact Model.read_sup.mpr ⟨h,k⟩
  typeOn hs A _ h := rear_type B hs (A := A) h
  split hs _ _ _ h := split B hs h
  insert {s} hs {h} hh _ _ hx A f := by
    let r := B.screen A s h
    let t := B.screen A sᶜ h
    let i := AddMonoidHom.id A
    have e : Em.c B.geo (A.prod A) 0 ≤ splice r t i := by
      rw [← splice_c i]
      exact splice_mono i (B.c_zero_le_screen A hs hh) (B.c_zero_le_screen A hs.compl hh)
    have q := quotient_split (splice r t i)
    rw [← listen,listen_screen B A hs hh] at q
    obtain ⟨y,hy,g,d⟩ := witness hx e q (sees_low hx A f)
    obtain ⟨a,b⟩ := (sees_splice _ _ _ _ _).mp g
    exact ⟨y,hy,b,a,d⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank

