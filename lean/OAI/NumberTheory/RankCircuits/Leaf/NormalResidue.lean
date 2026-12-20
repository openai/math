module

public import OAI.NumberTheory.RankCircuits.Leaf.Normal
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Normal
open NSA Growth Scale

variable {g : Scale}

@[internal] def howe (σ a : ℝˢ) : ℝˢ := ★(owe σ a)

section
variable (σ a τ b : ℝˢ)

@[trop_trigger howe] theorem howe_bounds :
    0 ≤ howe σ a ∧ howe σ a ≤ |σ| + |a| := by
  standardize; exact ⟨owe_nonneg ..,owe_le ..⟩

theorem howe_lip :
    |howe σ a - howe τ b| ≤ |σ-τ| + |a-b| := by standardize; exact owe_lip ..

theorem howe_scale {t : ℝˢ} (p : 0 ≤ t) :
    howe (t*σ) (t*a) = t * howe σ a := by
  standardize with p; exact owe_scale _ _ p

theorem howe_zero : howe 0 a = max a 0 := by standardize; exact owe_zero _

end

def rowe (σ a : g.R) : g.R := g.res (howe σ.val a.val)



section
variable (σ a τ b : g.R)

@[trop_trigger rowe] theorem val_rowe :
    g.Tiny ((rowe σ a).val - howe σ.val a.val) := by unfold rowe; rtrop

theorem res_owe {σ a : ℝˢ} (s : g.Mod σ) (m : g.Mod a) :
    g.res (howe σ a) = rowe (g.res σ) (g.res a) := by
  rtrop [howe_lip σ a (g.res σ).val (g.res a).val]

@[legal] theorem legal_rowe : Legal (rowe (g:=g)) :=
  legal_binary howe (by legal) fun _ _ s m => ⟨by trop,res_owe s m⟩

theorem rowe_nonneg : 0 ≤ rowe σ a := by rtrop

theorem rowe_le : rowe σ a ≤ |σ| + |a| := by rtrop

theorem rowe_lip : |rowe σ a - rowe τ b| ≤ |σ-τ| + |a-b| := by
  rtrop [howe_lip σ.val a.val τ.val b.val]

theorem rowe_scale {t : g.R} (p : 0 ≤ t) :
    rowe (t*σ) (t*a) = t * rowe σ a := by
  unfold rowe
  rw [Scale.R.val_mul,Scale.R.val_mul, howe_scale _ _ (t:=t.val) p, Scale.res_mul (by trop) (by trop)]
  simp

theorem rowe_zero : rowe 0 a = max a 0 := by
  have h : g.Tiny ((rowe 0 a).val - howe 0 a.val) := val_rowe _ _
  rtrop [howe_zero a.val]

end

@[internal] def htail (σ a : ℝˢ) : ℝˢ := ★(tail σ a)

section
variable (σ a τ b : ℝˢ)

@[trop_trigger htail] theorem htail_bounds :
    0 ≤ htail σ a ∧ htail σ a ≤ |σ| + |a| := by
  standardize; exact ⟨tail_nonneg ..,tail_le ..⟩

theorem htail_lip :
    |htail σ a - htail τ b| ≤ |σ-τ| + |a-b| := by standardize; exact tail_lip ..

theorem htail_scale {t : ℝˢ} (p : 0 ≤ t) :
    htail (t*σ) (t*a) = t * htail σ a := by
  standardize with p; exact tail_scale _ _ p

theorem htail_zero : htail 0 a = max a 0 := by standardize; exact tail_zero _

end

def rtail (σ a : g.R) : g.R := g.res (htail σ.val a.val)



section
variable (σ a τ b : g.R)

@[trop_trigger rtail] theorem val_rtail :
    g.Tiny ((rtail σ a).val - htail σ.val a.val) := by unfold rtail; rtrop

theorem res_tail {σ a : ℝˢ} (s : g.Mod σ) (m : g.Mod a) :
    g.res (htail σ a) = rtail (g.res σ) (g.res a) := by
  rtrop [htail_lip σ a (g.res σ).val (g.res a).val]

@[legal] theorem legal_rtail : Legal (rtail (g:=g)) :=
  legal_binary htail (by legal) fun _ _ s m => ⟨by trop,res_tail s m⟩

theorem rtail_nonneg : 0 ≤ rtail σ a := by rtrop

theorem rtail_le : rtail σ a ≤ |σ| + |a| := by rtrop

theorem rtail_lip : |rtail σ a - rtail τ b| ≤ |σ-τ| + |a-b| := by
  rtrop [htail_lip σ.val a.val τ.val b.val]

theorem rtail_scale {t : g.R} (p : 0 ≤ t) :
    rtail (t*σ) (t*a) = t * rtail σ a := by
  unfold rtail
  rw [Scale.R.val_mul,Scale.R.val_mul, htail_scale _ _ (t:=t.val) p, Scale.res_mul (by trop) (by trop)]
  simp

theorem rtail_zero : rtail 0 a = max a 0 := by
  have h : g.Tiny ((rtail 0 a).val - htail 0 a.val) := val_rtail _ _
  rtrop [htail_zero a.val]

end

theorem howe_le_tail (σ a : ℝˢ) : howe σ a ≤ htail σ a := by
  standardize; exact owe_le_tail ..

theorem rowe_le_tail (σ a : g.R) : rowe σ a ≤ rtail σ a := by
  rtrop [howe_le_tail σ.val a.val]

theorem htail_exp (σ a : ℝˢ) : htail σ a ≤ hexp (a + σ^2) := by
  standardize; exact tail_exp ..

theorem htail_ui {b σ a : ℝˢ} (p : 0 < b) (q : σ ≼ b) (pa : 0 ≤ a) (qa : b ≺ a) :
    htail σ (-a) ≺ b := by
  have s := htail_scale (σ/b) (-a/b) p.le
  rw [mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne'] at s
  have e := htail_exp (σ/b) (-a/b)
  have bound (x : ℝˢ) : hexp x * (-x+1) ≤ 1 := by
    standardize
    calc
      _ ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have := bound (-a/b + (σ/b)^2)
  trop

theorem rtail_ui {b : ℝˢ} {σ a : g.R}
    (p : 0 < b) (q : σ.val ≼ b) (pa : 0 ≤ a) (qa : b ≺ a.val) :
    (rtail σ (-a)).val ≺ b := by
  have h : htail σ.val (-a).val ≺ b := htail_ui p q pa qa
  rtrop [show 0 ≤ rtail σ (-a) from rtail_nonneg ..]

end OAI.NumberTheory.RankCircuits.Normal
