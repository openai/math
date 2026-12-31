module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Tests
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart.ChartOps
import OAI.NumberTheory.Langlands.CutTilt
import OAI.NumberTheory.Langlands.Degree.HN

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle
open scoped Matrix.Norms.Elementwise

variable {L : Type} [CompleteLattice L] [Ranked L]

/-- Rail score: core net biased toward a target. -/
def urge (c : Chart L (Fin 2)) (U : Test₂) (p : ℝ) (t x : L) :=
  c.d U x + p*rk x - 2*p*gap x t

structure Rail (c : Chart L (Fin 2)) (U : Test₂) (p : ℝ) {n}
    (F : FlagChain L n) (T : Fin (n+1) → L) : Prop where
  valid : U ∈ tests (Fin 2)
  pos : 0 < p
  reg : c.IsGrade F
  guide (j) : j ≠ 0 → j ≠ Fin.last n →
    ∀ x, c.reg x → urge c U p (T j) x ≤ urge c U p (T j) (F.cut j)

variable [CutOK L] {c : Chart L (Fin 2)} {U : Test₂} {p : ℝ}

private lemma leaders (cl : c.Closed)
    (hu : U ∈ interior (tests (Fin 2))) (hp : 0 < p) :
    ∃ f : L → L, (∀ x, c.reg (f x)) ∧ Monotone f ∧
    ∀ x y, c.reg y → urge c U p x y ≤ urge c U p x (f x) := by
  obtain ⟨D,m⟩ := cl U hu
  let J (t : L) : CutTilt L := [(NNReal.mk (2*p) (by positivity),t)]
  let E (t : L) := D + (J t).degree
  let f (t : L) := (E t).hn.ge p
  have opt t : (E t).IsOpt p (f t) := (E t).opt_hn_ge p
  have reg t : c.reg (f t) := by
    by_contra n
    exact (opt t).ne_bot (by simp [E,m.off n])
  have score t y (hy : c.reg y) :
      (E t).net p y = ↑(urge c U p t y) := by
    simp only [Degree.net,E,Degree.add_apply,m.on hy,CutTilt.degree_apply,J,
      CutTilt.bonus_cons,CutTilt.bonus_nil]
    unfold urge gap
    norm_cast
    ring
  have val t : (E t).profit p = urge c U p t (f t) := by
    have h := score t _ (reg t)
    rw [(opt t : (E t).net p (f t) = _)] at h
    exact_mod_cast h
  have w t y (hy : c.reg y) : urge c U p t y ≤ urge c U p t (f t) := by
    have h := (E t).net_le_profit p y
    rw [score t y hy,val] at h
    exact_mod_cast h
  refine ⟨f,reg,?_,w⟩
  intro a b h
  have d : c.d U (f a) + c.d U (f b) ≤
      c.d U (f a ⊔ f b) + c.d U (f a ⊓ f b) :=
    c.supermod _ (interior_subset hu) (reg a) (reg b)
  have s := gap_sup_add_gap_inf (f a) (f b) a b
  rw [sup_eq_right.mpr h,inf_eq_left.mpr h] at s
  have r := c.reg_sup (reg a) (reg b)
  suffices (E b).IsOpt p (f a ⊔ f b) from le_trans le_sup_left this.le_hn_ge
  rw [Degree.IsOpt,val,score _ _ r]
  congr 1
  apply (w _ _ r).antisymm
  have v := w a _ (c.reg_inf (reg a) (reg b))
  unfold urge at v ⊢
  linarith [mul_le_mul_of_nonneg_left s hp.le,
    congrArg (p * ·) (rk_sup_add_rk_inf (f a) (f b))]

theorem hasRail (cl : c.Closed) (hu : U ∈ interior (tests (Fin 2))) (hp : 0 < p)
    {n : ℕ} (hn : 0 < n) {T : Fin (n+1) → L} (mono : Monotone T) :
    ∃ F : FlagChain L n, Rail c U p F T := by
  obtain ⟨f,r,m,g⟩ := leaders cl hu hp
  let cut (i : Fin (n+1)) := if i = 0 then ⊥ else if i = Fin.last n then ⊤ else f (T i)
  have ze : (0 : Fin (n+1)).val = 0 := rfl
  have la : (Fin.last n).val = n := rfl
  have h : Monotone cut := by
    intro i j ij
    unfold cut
    split
    · exact bot_le
    rw [ite_eq_right (show j ≠ 0 by omega)]
    by_cases l : j = Fin.last n
    · rw [ite_eq_left l]; exact le_top
    rw [ite_eq_right (show i ≠ Fin.last n by omega),ite_eq_right l]
    exact m (mono ij)
  refine ⟨⟨cut,h,by simp [cut],by unfold cut; rw [ite_eq_right (show Fin.last n ≠ 0 by omega),ite_eq_left rfl]⟩,
    interior_subset hu,hp,?_,?_⟩
  · intro j
    change c.reg (cut j)
    unfold cut
    split_ifs
    · exact c.reg_bot
    · exact c.reg_top
    · exact r _
  · intro j i k x rx
    simpa [cut,i,k] using g (T j) x rx

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
