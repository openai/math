module

public import OAI.NumberTheory.RankCircuits.QPrice.Diagonal

/-!
# Site maps and scaling
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

variable {X : Type} [Finite X]

section

variable {S' : Type} (f : S' → S)

def pull : QPrice S' v na k where
  val L := p.val (L.map f)
  val_eq_bot := p.val_eq_bot
  val_tmul := by intros; rw [Layout.map_prod, p.val_tmul]
  val_smul := by intros; rw [p.val_smul]
  mono_kernel hf hi h :=
    p.mono_kernel (by rw [← Layout.map_prod]; exact hf.map f) hi h
  binary s hs := by
    classical
    obtain ⟨c,h⟩ := p.binary (s.image f) (hs.image f)
    refine ⟨c, fun L hL => h (L.map f) ?_⟩
    rw [L.supp_map, Finset.coe_image]
    exact Set.image_mono hL

lemma pull_val (L : Layout S' X) (T) : (p.pull f).val L T = p.val (L.map f) T := rfl

lemma pull_real (L : Layout S' X) (T) : (p.pull f).real L T = p.real (L.map f) T := rfl

lemma pull_width [DecidableEq S] (s : Finset S') :
    (p.pull f).width s = p.width (s.image f) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.image_empty, width_empty, width_empty]
  have : Nonempty (↥s) := hs.to_subtype
  rw [← mul_left_inj' (Real.log_pos (show (1:ℝ) < Fintype.card Bool by simp)).ne',
    ← WithBot.coe_eq_coe, ← val_shared, pull_val, ← push_shared]
  refine p.val_uniform (hs.image f) _ (fun a i j => ⟨?_, ?_⟩)
  · intro h ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact h b rfl ⟨b,hb⟩ rfl
  · intro e b hb c hc
    subst b
    exact e (Finset.mem_image.mpr ⟨_,c.property,hb⟩)

lemma pull_dist (a b : S') : (p.pull f).dist a b = p.dist (f a) (f b) := by
  classical
  simp [dist_eq, pull_width]

end

section

variable {r : ℝ}

def scale (hr : 0 ≤ r) : QPrice S v na (r*k) where
  val L T := scaleBot r (p.val L T)
  val_eq_bot := scaleBot_eq_bot.trans p.val_eq_bot
  val_tmul := by intros; rw [p.val_tmul, scaleBot_add]
  val_smul := by intros; rw [p.val_smul, scaleBot_add, scaleBot_scaleBot]
  mono_kernel hf hi h := scaleBot_mono hr (p.mono_kernel hf hi h)
  binary s hs := by
    obtain ⟨c,h⟩ := p.binary s hs
    refine ⟨r*c, fun L hL T U => ?_⟩
    rw [← scaleBot_coe, ← (scaleBot_mono hr).map_max, ← scaleBot_add]
    exact scaleBot_mono hr (h L hL T U)

variable (hr : 0 ≤ r)

lemma scale_val (L : Layout S X) (T) :
    (p.scale hr).val L T = scaleBot r (p.val L T) := rfl

lemma scale_real (L : Layout S X) (T) :
    (p.scale hr).real L T = r * p.real L T := by
  unfold real
  rw [scale_val]
  cases p.val L T
  · exact (mul_zero _).symm
  · rfl

lemma scale_width (s : Finset S) : (p.scale hr).width s = r * p.width s := by
  unfold width
  rw [scale_real, mul_div_assoc]

lemma scale_dist (a b : S) : (p.scale hr).dist a b = r * p.dist a b := p.scale_width hr _

end

end OAI.NumberTheory.RankCircuits.QPrice
