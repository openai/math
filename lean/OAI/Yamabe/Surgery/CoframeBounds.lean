module

public import OAI.Yamabe.Surgery.CoframePairIdentities
public import OAI.Yamabe.Surgery.CalibrationTestBound
import OAI.Yamabe.Surgery.CalibrationBounds

namespace OAI

/-! # Estimates for a pair of Lines -/

set_option autoImplicit false
public noncomputable section
namespace Yamabe.Surgery.SurfaceCalibration

open Manifolds

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B : ℝ}

lemma Representable.testBound {a : SurfaceCalibration E} (ha : a.Representable) {p}
    (hp : p ∈ a.phaseClass) :
    UnitBallBound a.metric 1 p.1 := by
  rw [← ha.complexGram hp]
  exact UnitBallBound.complexGram _

lemma testBound_flip {a : SurfaceCalibration E} {g : Gram E}
    (h : ∀ p ∈ a.phaseClass, UnitBallBound g A p.2) :
    ∀ p ∈ a.flip.phaseClass, UnitBallBound g A p.2 := by
  rintro _ ⟨p,hp,rfl⟩
  exact (h p hp).conjPart

lemma testBound_signed {a : SurfaceCalibration E} {g : Gram E}
    (h : ∀ p ∈ a.phaseClass, UnitBallBound g A p.2) (s : ℤ) :
    ∀ p ∈ (a.signed s).phaseClass, UnitBallBound g A p.2 := by
  unfold signed
  split
  · exact h
  · exact testBound_flip h

lemma testBound_pull {a : SurfaceCalibration E}
    (h : ∀ p ∈ a.phaseClass, UnitBallBound a.metric A p.2) (L : F →L[ℝ] E) :
    ∀ p ∈ (a.pull L).phaseClass, UnitBallBound (a.pull L).metric A p.2 := by
  rintro _ ⟨p,hp,rfl⟩
  exact (h p hp).pull _

lemma testBound_ofFrame {g : Gram E} {n : Alternating E ℂ 2}
    (hn : UnitBallBound g A n) (e : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) :
    ∀ p ∈ (ofFrame e q l n).phaseClass, UnitBallBound g A p.2 := by
  rintro _ ⟨c,hc,rfl⟩
  simpa only [hc, one_mul] using hn.smul_complex c

lemma testBound_fuse {g : Gram E} {e f : Alternating E ℂ 1} {n m : Alternating E ℂ 2}
    (he : UnitBallBound g 1 e) (hf : UnitBallBound g 1 f)
    (hn : UnitBallBound g A n) (hm : UnitBallBound g B m) :
    UnitBallBound g (3*A + 3*B) (fuse e f n m) := by
  have h : UnitBallBound g (3*A) (n ⋏ᵢ f) := by
    simpa only [show Nat.choose 3 2 = 3 from rfl, mul_one, Nat.cast_ofNat] using hn.complexWedge hf
  have h' : UnitBallBound g (3*B) (e ⋏ᵢ m) := by
    simpa only [show Nat.choose 3 1 = 3 from rfl, mul_one, Nat.cast_ofNat] using he.complexWedge hm
  exact h.sub h'

section
variable {a b : SurfaceCalibration E}

lemma g_le_pair_left (hb : b.Representable) (a : SurfaceCalibration E) (x : E) :
    a.metric x x ≤ (a.pair b).metric x x :=
  le_add_of_nonneg_right (hb.nonneg x)

lemma g_le_pair_right (ha : a.Representable) (b : SurfaceCalibration E) (x : E) :
    b.metric x x ≤ (a.pair b).metric x x :=
  le_add_of_nonneg_left (ha.nonneg x)

lemma testBound_pair (ha : a.Representable) (hb : b.Representable)
    (h₁ : ∀ p ∈ a.phaseClass, UnitBallBound (a.pair b).metric A p.2)
    (h₂ : ∀ p ∈ b.phaseClass, UnitBallBound (a.pair b).metric B p.2) :
    ∀ p ∈ (a.pair b).phaseClass, UnitBallBound (a.pair b).metric (3*A + 3*B) p.2 := by
  rintro _ ⟨u,hu,v,hv,c,hc,rfl⟩
  simpa only [hc, one_mul] using (testBound_fuse
    ((ha.testBound hu).mono_gram (g_le_pair_left hb a))
    ((hb.testBound hv).mono_gram (g_le_pair_right ha b))
    (h₁ u hu) (h₂ v hv)).smul_complex c

lemma testBound_pair' (ha : a.Representable) (hb : b.Representable)
    (h₁ : ∀ p ∈ a.phaseClass, UnitBallBound a.metric A p.2)
    (h₂ : ∀ p ∈ b.phaseClass, UnitBallBound b.metric B p.2) :
    ∀ p ∈ (a.pair b).phaseClass, UnitBallBound (a.pair b).metric (3*A + 3*B) p.2 :=
  testBound_pair ha hb (fun _ hp => (h₁ _ hp).mono_gram (g_le_pair_left hb a))
    (fun _ hp => (h₂ _ hp).mono_gram (g_le_pair_right ha b))

lemma testBound_l_pair (ha : a.Representable) (hb : b.Representable)
    (h₁ : UnitBallBound a.metric A a.logDerivative) (h₂ : UnitBallBound b.metric B b.logDerivative) :
    UnitBallBound (a.pair b).metric (A+B) (a.pair b).logDerivative :=
  (h₁.mono_gram (g_le_pair_left hb a)).add (h₂.mono_gram (g_le_pair_right ha b))

end

variable {a : SurfaceCalibration E} {b : SurfaceCalibration F}
open ContinuousLinearMap

lemma testBound_prod (ha : a.Representable) (hb : b.Representable)
    (h₁ : ∀ p ∈ a.phaseClass, UnitBallBound a.metric A p.2)
    (h₂ : ∀ p ∈ b.phaseClass, UnitBallBound b.metric B p.2) :
    ∀ p ∈ (a.prod b).phaseClass, UnitBallBound (a.prod b).metric (3*A + 3*B) p.2 :=
  testBound_pair' (ha.pull (fst ℝ E F)) (hb.pull (snd ℝ E F))
    (testBound_pull h₁ _) (testBound_pull h₂ _)

lemma testBound_l_prod (ha : a.Representable) (hb : b.Representable)
    (h₁ : UnitBallBound a.metric A a.logDerivative) (h₂ : UnitBallBound b.metric B b.logDerivative) :
    UnitBallBound (a.prod b).metric (A+B) (a.prod b).logDerivative :=
  testBound_l_pair (ha.pull (fst ℝ E F)) (hb.pull (snd ℝ E F))
    (h₁.pull _) (h₂.pull _)

end Yamabe.Surgery.SurfaceCalibration

end

end OAI
