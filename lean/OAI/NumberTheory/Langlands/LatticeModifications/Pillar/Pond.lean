module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Bonus
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.ArcGap
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Height expense

Raw billing mod a power `r` of the depth scalar.

Pond cost = length of quotient by r.

* ≤ n times the single-step quotient length.
* Density estimate: Restricting U to the image A of an insertion
  before computing its drop relative to V costs at most Pond(coker),
  provided V contains the height.
* Reflection estimate: Pull of height from target costs at most
  Pond(ker) + Pond(coker) relative to the height at source.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Pond

open PIT Fire
open scoped Ac

variable {B : Bench} (p : Lamp B) (n : ℕ)

def ice (X : p.C) : Mor X X :=
  snow (p.τ.app X) n

def cap (X : p.C) : Sb X :=
  (ice p n X).range

def bill (X : p.C) :=
  len p.C X - (len p.C).sb (cap p n X)

variable {X Y : p.C}

theorem natural (f : Mor X Y) : f ≫ₐ ice p n Y = ice p n X ≫ₐ f := by
  induction n with
  | zero => simp [ice,snow]
  | succ n h =>
    have t : f ≫ₐ p.τ.app Y = p.τ.app X ≫ₐ f := p.τ.natural f
    change _ ≫ₐ ice p n _ ≫ₐ _ = _
    rw [← Mor.seq_assoc, h, Mor.seq_assoc,t,← Mor.seq_assoc]
    rfl

theorem push (f : Mor X Y) : f.push (cap p n X) ≤ cap p n Y := by
  rw [cap, ← Mor.range_seq, ← natural,Mor.range_seq]
  exact Mor.push_le_range ..


theorem wr_ice (g : p.Good) (X E : B.N) :
    p.eye.active.wr (ice p n (p.eval X)) E = ice p n (p.eval (X ⊗ₒ E)) := by
  induction n with
  | zero => exact p.eye.active.wr_aid ..
  | succ n h =>
    change p.eye.active.wr (ice p n _ ≫ₐ _) _ = _
    rw [Active.wr_seq,h,← g.wr]
    rfl

theorem wr_cap (g : p.Good) (X E : B.N) :
    p.wr (cap p n (p.eval X)) E = cap p n (p.eval (X ⊗ₒ E)) := by
  rw [cap,g.bright.wr_range,wr_ice _ _ g]
  rfl

theorem nonneg (X) : 0 ≤ bill p n X :=
  sub_nonneg.mpr (((len _).sb_mono le_top).trans_eq ((len _).sb_top _))

theorem le (X) :
    p.factor * bill p n X ≤ (n : ℝ) * p.ν X := by
  induction n with
  | zero => simp [bill,cap,ice,snow]
  | succ n h =>
    have c : p.ν X = p.factor * (len p.C X - (len _).rk (p.τ.app X)) :=
      p.film.cost _
    rw [Nat.cast_succ,add_mul,one_mul]
    refine le_trans ?_ (add_le_add h le_rfl)
    rw [c,← mul_add]
    apply mul_le_mul_of_nonneg_left _ p.pos.le
    change _ - (len _).rk (ice p n X ≫ₐ p.τ.app X) ≤
      _ - (len _).rk (ice p n X) + _
    linarith only [(len p.C).le_rk_seq_add (ice p n X) (p.τ.app X)]

private abbrev film : Film where
  H := p.H
  τ := ⟨ice p n,natural p n⟩
  factor := 1
  pos := one_pos

private theorem cost (X) : bill p n X = (film p n).ν X := by
  rw [Film.cost]
  exact (one_mul _).symm

theorem defect (U V : Sb X) : bill p n (U.defect V) =
    lag (len _) U V - lag (len _) ((ice p n X).push U) V := by
  rw [cost, Film.ν_defect,← lag_defect,← lag_defect]
  exact one_mul _

/-- Rounding a residual receipt comparison after capping both sides. -/
theorem round {U V W : Sb X} (h : U ⊓ V ≤ W) (t : cap p n X ≤ W) :
    lag (len _) U W ≤ bill p n (U.defect V) := by
  have a : (ice p n X).push U ≤ U := by
    rw [← U.range_incl, ← Mor.range_seq,natural,Mor.range_seq]
    exact Mor.push_le_range ..
  have b : (ice p n X).push U ≤ W := le_trans (Mor.push_le_range ..) t
  have d : lag (len _) ((ice p n X).push U) V ≤ lag (len _) (U ⊓ W) V :=
    sub_le_sub ((len _).sb_mono (sup_le_sup_right (le_inf a b) _)) le_rfl
  rw [lag_inf _ (U ⊓ W), inf_right_comm, inf_eq_left.mpr h] at d
  rw [defect,lag_inf,lag_inf]
  linarith only [d]

theorem dense (U R : Sb X) {W : Sb X} (t : cap p n X ≤ W) :
    lag (len _) U W ≤ lag (len _) (U ⊓ R) W + bill p n R.quot := by
  have a : lag (len _) U ((U ⊓ R) ⊔ W) ≤ bill p n R.quot := by
    refine (round p n (V := R) le_sup_left (t.trans le_sup_right)).trans ?_
    rw [cost,cost]
    exact (film p n).monic (R.proj.push U).incl_monic
  unfold lag at *
  rw [← sup_assoc, sup_inf_self] at a
  linarith only [a]

theorem reflect (f : Mor X Y) :
    lag (len _) (f.pull (cap p n Y)) (cap p n X) ≤
      bill p n f.ker.obj + bill p n f.range.quot := by
  have a : bill p n X ≤ bill p n f.ker.obj + bill p n Y := by
    rw [cost,cost,cost]
    exact (film p n).ker f
  have b := dense p n ⊤ f.range le_rfl
  rw [top_inf_eq,← Mor.push_top, ← lag_pull] at b
  simp only [lag, top_sup_eq, Length.sb_top, Mor.push_top] at b
  rw [lag, sup_eq_left.mpr ((Mor.push_le_iff ..).mp (push p n f))]
  unfold bill at *
  linarith only [a,b]

/-- Amplification on wires. -/
theorem wr_quot (g : p.Good) {X} (U : p.Cut X) (E : B.N) :
    p.ν (p.wr U E).quot = p.ν U.quot * B.rank E := by
  rw [p.ν_quot,p.ν_quot,g.ν_tensor,g.deep_wr]
  have d := g.len_defect_wr U (p.deep _) E
  unfold Sb.defect at d
  rw [sub_mul,mul_assoc]
  exact congrArg (fun t => _ - p.factor * t) d

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Pond
