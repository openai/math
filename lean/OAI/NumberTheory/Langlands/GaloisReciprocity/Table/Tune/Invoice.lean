module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Erase
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Toll

/-!
# Charge edited offsets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] {Q : Quest t R}
  (a : Tune Q)

/-- Schedule of expenses (threshold in player units). -/
structure Bill where
  area : a.Player → a.Sub
  here (p) : area (some p) ≤ a.work
  there : area none ≤ block (active a.c.l)
  tip : a.Player → ℝ

/-- Expense test. -/
def tax (p A) (s) := a.ask (a.X p A) (a.heat p s)

lemma tax_zero (p) : (a.tax p ⊥ 0).yes = ⊤ := by
  change a.see (fun i => ((a.C i p).X ⊥).pos.ge _) = a.see (fun _ => ⊤)
  refine congrArg a.see (funext fun i => ?_)
  rw [heat,zero_mul]
  simpa only [Chamber.hot,spanLen_bot,zero_mul,sub_zero] using (a.sharp i p).sound.hot_bot

/-- Player totals. -/
def due (f : a.Player → ℝ) :=
  (∑ᶠ p, f (some p)) + a.n*f none

lemma due_units (f : a.Player → ℝ) (z) (i) :
    (∑ᶠ p, (z*a.c.q i + f (some p)*a.c.q i)) + (z*a.unit i none + f none*a.unit i none) =
      (a.N*z + a.due f)*a.c.q i := by
  let := Fintype.ofFinite a.Main
  unfold due
  rw [finsum_eq_sum_of_fintype,Finset.sum_add_distrib,← Finset.sum_mul,
    ← finsum_eq_sum_of_fintype, finsum_const, a.card_Main, finsum_eq_sum_of_fintype,
    ← Finset.sum_mul,a.total,Nat.cast_add,unit]
  ring

namespace Bill

variable {a} (b : a.Bill)

def U := a.due b.tip

def W := a.due fun p => spanLen (b.area p)

def Paid (x : a.scene.F) : Prop := ∀ p, x ≤ (a.tax p (b.area p) (b.tip p)).yes

omit [Finite R] in
lemma active (p) : b.area p ≤ block (Table.active a.c.l) := by
  cases p
  · exact b.there
  · exact (b.here _).trans a.work_active

variable (i : ℕ)

/-- Input offset conditions per player. -/
def fees (p) :=
  (a.O p i).pos.ge (a.heat p a.c.u i) ⊓
    (a.X p (b.area p) i).pos.ge (a.heat p (b.tip p) i)

structure Settles (y : Blade R a.c.k (a.d i).toDesk) : Prop where
  sharp : y.Sharp Q.c Q.r a.rest (a.temp a.M i) (a.temp (a.N*a.c.o + b.W) i)
  offset : (⨅ p, b.fees i p) ≤ y.O.pos.ge (a.temp (a.N*a.c.u + b.U) i)
  pivots : (⨅ p, (a.C i (some p)).pivot (a.c.q i) (a.temp a.e i)) ≤
    y.C.pivot (a.temp a.M i) (a.eps*a.temp a.M i)
  row (h) (u : a.Main → ℝ) : (⨅ p, (a.D (some p) 0 h i).pos.ge (u p)) ≤
    (y.C.D 0 0 h).pos.ge (∑ᶠ p, u p)

def toll (p) := (a.native_sharp i p).toll (b.active p)

def claim (p) := a.heat p a.c.u i + a.heat p (b.tip p) i

lemma earn_fee (p) : b.fees i p ≤
    (a.gate i p).f ((b.toll i p).O.pos.ge (b.claim i p)) := by
  have e := earn (F:=(a.native i p).O.pos) (G:=((a.native i p).C.X (b.area p)).pos)
    (a:=a.heat p a.c.u i) (b:=a.heat p (b.tip p) i) inf_le_left inf_le_right
  have f := (a.gate i p).f.mono e
  rw [(a.gate i p).f.app_inf] at f
  exact f

lemma leaf (p) :
    (show Blade R a.c.k (a.c.d i).toDesk from b.toll i (some p)).Sharp
      Q.c Q.r a.rest (a.c.q i) (a.c.o*a.c.q i + spanLen (b.area (some p))*a.c.q i) :=
  (a.native_sharp i (some p)).shrink (b.active _) a.rest_le ((b.here _).trans a.work_rest)

lemma settle : ∃ y, b.Settles i y := by
  obtain ⟨z,c,h⟩ := (a.core_stack i).sing (b.leaf i)
  rw [finsum_const,a.card_Main] at h
  let f := (a.rig i).stem
  let g := (a.rig i).hose
  let F : Desk.Fusion f g := (a.rig i).fusion
  let P := (b.toll i none).O
  refine ⟨z.pay F P, ?_, ?_, ?_, ?_⟩
  · rw [temp,temp,W,← a.due_units]
    exact h.pay F ((a.native_sharp i none).toll_flat _) ((a.native_sharp i none).toll_bell _)
  · rw [temp,U,← a.due_units]
    apply earn (F:=(z.O.push f.fone).pos) (G:=(P.push g.fone).pos)
    · refine le_trans ?_ (c.push f .offset (fun p => b.claim i (some p)))
      exact le_iInf fun p => (iInf_le _ (some p)).trans (b.earn_fee ..)
    · exact (iInf_le _ none).trans (b.earn_fee ..)
  · have e := (c.push f).pivot (a.c.q i) (a.temp a.e i)
    rw [a.card_Main] at e
    have le : a.M*a.temp a.e i ≤ a.eps*a.temp a.M i := by
      rw [temp,temp,mul_left_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [a.few,a.ep])
        (mul_nonneg (Nat.cast_nonneg _) (a.c.pos i).le)
    refine le_trans ?_ (e.trans (Chamber.pivot_mono _ le))
    refine iInf_mono fun p => ?_
    rw [C,x,Blade.push_C,Chamber.pivot_push]
    exact le_rfl
  · intro l u
    simp only [D,map_zero]
    exact c.push f (.row l) u

end Bill
end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
