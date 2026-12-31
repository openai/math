module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Read
public import OAI.NumberTheory.Langlands.Obs.Metric
public import OAI.NumberTheory.Langlands.TermSubst
public import OAI.NumberTheory.Langlands.PPTerm.Cost
import OAI.NumberTheory.Langlands.RawPP.Length.Mono.CostBound
import OAI.NumberTheory.Langlands.CutsGap
import Mathlib.Tactic.Linarith

/-!
# Basic rules for comparing readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {p q r : WinRead S} {d : ℝ}
variable {V : C → Type*} {I : Type*} {X Y : C}

namespace Good

variable (h : p.Good d)

include h

theorem sp_bot : p.sp (⊥ : S.pred X) = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  simp only [h.rk_sp, RankPP.rk_bot, mul_zero, le_refl]

def obs : Obs S.toRankPP p.toRankPP where
  sp := p.sp
  scale := max d 0
  sp_bot := h.sp_bot
  sp_top := h.sp_top
  inc := h.inc
  nonneg := le_max_right _ _
  len := h.rk_sp

theorem rk_top :
    rk (⊤ : p.pred X) = max d 0 * S.mass X := by
  rw [← h.sp_top, h.rk_sp]; rfl

theorem rk_le (x : p.pred X) : rk x ≤ max d 0 * S.mass X := by
  rw [← h.rk_top]; exact rk_mono le_top

theorem val_le (t : PPTrial V I X) (x : ∀ {Y}, V Y → S.pred Y) (a : I → ℝ) :
    p.val t x a ≤ max d 0 * S.mass X := h.rk_le _

theorem gap_sp (x y : S.pred X) : gap (p.sp x) (p.sp y) ≤ max d 0 * gap x y :=
  h.obs.gap_sp_le ..

theorem dist_sp (x y : S.pred X) : dist (p.sp x) (p.sp y) ≤ max d 0 * dist x y :=
  h.obs.dist_sp_le ..

theorem dist_mark (t u : ℝ) (X : C) :
    dist (p.mark t X) (p.mark u X) ≤ |t-u| * S.mass X := by
  wlog htu : t ≤ u generalizing t u
  · rw [dist_comm, abs_sub_comm]
    exact this _ _ (le_of_not_ge htu)
  calc
    dist (p.mark t X) (p.mark u X)
        = rk (p.mark t X) - rk (p.mark u X) := by
          rw [dist_comm]; exact rdist_of_le (h.anti htu X)
    _ ≤ _ := by
      rw [h.rk_mark, h.rk_mark, ← sub_mul]
      apply mul_le_mul_of_nonneg_right _ (S.mass_nonneg _)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htu)]
      rw [sub_le_iff_le_add]
      apply max_le _ (add_nonneg (sub_nonneg.mpr htu) (le_max_right ..))
      have ha : max u 0 ≤ u-t+max t 0 := max_le
        (by linarith only [le_max_left t 0]) (add_nonneg (sub_nonneg.mpr htu) (le_max_right ..))
      linarith only [ha, le_max_left (max d 0 - max u 0) 0]

theorem dist_trial (t : PPTrial V I X) (x y : ∀ {Y}, V Y → S.pred Y) (a b : I → ℝ) :
    dist (p.trial t x a) (p.trial t y b) ≤
      t.cost (fun {Y} => Sum.elim
        (fun i => max d 0 * dist (x i) (y i))
        (fun i => |a i-b i| * S.mass Y)) := by
  rw [p.dist_eq]
  refine (p.mono.dist_eval ..).trans (t.cost_mono ?_)
  rintro Y (i|i) <;> rw [← p.dist_eq]
  · exact h.dist_sp ..
  · exact h.dist_mark ..

theorem abs_val (t : PPTrial V I X) (x y : ∀ {Y}, V Y → S.pred Y) (a b : I → ℝ) :
    |p.val t x a - p.val t y b| ≤
      t.cost (fun {Y} => Sum.elim
        (fun i => max d 0 * dist (x i) (y i))
        (fun i => |a i-b i| * S.mass Y)) :=
  (abs_rk_sub_le_rdist ..).trans (h.dist_trial ..)

end Good

section
variable (p : WinRead S)
  (x : ∀ {Y}, V Y → S.pred Y) (a : I → ℝ)

theorem val_nonneg (t : PPTrial V I X) : 0 ≤ p.val t x a :=
  p.rk_nonneg _

theorem trial_cut (i : V X) : p.trial (.cut i) x a = p.sp (x i) := rfl

theorem trial_mark (i : I) :
    p.trial (X := X) (.mark i) x a = p.mark (a i) X := rfl

theorem trial_top : p.trial (X := X) .top x a = ⊤ := rfl
theorem trial_bot : p.trial (X := X) .bot x a = ⊥ := rfl

theorem trial_sup (t u : PPTrial V I X) :
    p.trial (t.sup u) x a = p.trial t x a ⊔ p.trial u x a := rfl

theorem trial_inf (t u : PPTrial V I X) :
    p.trial (t.inf u) x a = p.trial t x a ⊓ p.trial u x a := rfl

theorem trial_map (f : Mor X Y) (t : PPTrial V I X) :
    p.trial (t.map f) x a = p.map f (p.trial t x a) := rfl

theorem trial_pre (f : Mor X Y) (t : PPTrial V I Y) :
    p.trial (t.pre f) x a = p.pre f (p.trial t x a) := rfl

theorem trial_rename {W : C → Type*} {J : Type*} (t : PPTrial W J X)
    (f : ∀ {Y}, W Y → V Y) (g : J → I) :
    p.trial (t.rename (Sum.map f g)) x a =
      p.trial t (fun j => x (f j)) (fun j => a (g j)) := by
  unfold trial PPTerm.read
  rw [PPTerm.eval_rename]
  congr 1
  funext _ i
  cases i <;> rfl

theorem val_rename {W : C → Type*} {J : Type*} (t : PPTrial W J X)
    (f : ∀ {Y}, W Y → V Y) (g : J → I) :
    p.val (t.rename (Sum.map f g)) x a =
      p.val t (fun j => x (f j)) (fun j => a (g j)) := by
  rw [val, trial_rename]
  rfl

end

namespace Same

theorem refl (p : WinRead S) : p.Same p := fun _ _ _ => rfl

theorem symm (h : p.Same q) : q.Same p := fun _ _ _ => (h ..).symm

theorem trans (h : p.Same q) (k : q.Same r) : p.Same r :=
  fun _ _ _ => (h ..).trans (k ..)

theorem of_core
    (h : ∀ ⦃Y⦄ (t : PPTrial S.pred ℝ Y),
      p.val t id id = q.val t id id) :
    p.Same q := by
  intro V I Y t x a
  simpa only [val_rename, id_eq] using h (t.rename (Sum.map x a))

theorem val (h : p.Same q)
    (t : PPTrial V I X) (x : ∀ {Y}, V Y → S.pred Y) (a : I → ℝ) :
    p.val t x a = q.val t x a := by
  simpa only [val_rename, id_eq] using h (t.rename (Sum.map x a)) id id

theorem dist_trial (h : p.Same q)
    (t u : PPTrial V I X) (x : ∀ {Y}, V Y → S.pred Y) (a : I → ℝ) :
    dist (p.trial t x a) (p.trial u x a) =
      dist (q.trial t x a) (q.trial u x a) := by
  refine (rdist_eq ..).trans (?_ : _ = rdist ..)
  rw [rdist_eq]
  exact congrArg₂ (· - ·) (h.val (t.sup u) x a) (h.val (t.inf u) x a)

theorem dist_sp (h : p.Same q) (x y : S.pred X) :
    dist (p.sp x) (p.sp y) = dist (q.sp x) (q.sp y) :=
  h.dist_trial (.cut x) (.cut y) id id

end Same

/-- Tensoring all variables with a spectator. -/
theorem Good.trial_cyl (h : p.Good d)
    {W : C → Type*} (t : PPTrial V I X)
    (f : ∀ {Z}, V Z → W (Z ⊗ₒ Y))
    (x : ∀ {Z}, V Z → S.pred Z) (y : ∀ {Z}, W Z → S.pred Z)
    (hc : ∀ ⦃Z⦄ (i : V Z), y (f i) = S.ten.cyl Y (x i))
    (a : I → ℝ) :
    p.trial (t.renameAlong (tRight Y) (Sum.map f id)) y a =
      p.ten.cyl Y (p.trial t x a) := by
  unfold trial PPTerm.read
  refine (PPTerm.eval_renameAlong ..).trans (?_ : _ = (p.ten.cylHom Y) _)
  rw [RawPP.Hom.app_eval_term]
  congr 1
  funext Z i
  cases i with
  | inl i =>
    change p.sp (y (f i)) = p.ten.cyl Y (p.sp (x i))
    rw [hc, h.sp_cyl]
  | inr i => exact (h.cyl_mark ..).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
