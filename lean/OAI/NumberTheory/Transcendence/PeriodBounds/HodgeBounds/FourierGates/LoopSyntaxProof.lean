module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ActualArrays
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.VariationBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ArrayBudgets

/-!
# Finite menu funding

Adapts TensorArrays.Stash: all bounds global; thinner than copies of the menu list.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice Circuit TensorArrays

variable {ι : Type} {F : Pod ι}
variable {A X : Safe F.C.mood}

private lemma via {a b c} (h : Thinner a b) (k : Thinner b c) : Thinner a c :=
  ⟨h.number.trans k.number,h.size.trans k.size,h.sites.trans k.sites⟩

private lemma same (a) : Thinner a a := ⟨le_rfl,le_rfl,fun _ => id⟩

private lemma duo {X Y : Type} (p : Tablet X) (q : Tablet Y) :
    Thinner p.clay (p.sum q).clay ∧ Thinner q.clay (p.sum q).clay := by
  exact ⟨Thinner.component (Tablet.bricks (Tablet.sides p q)) false,
    Thinner.component (Tablet.bricks (Tablet.sides p q)) true⟩

private lemma many {I : Type} [Fintype I] {a b : I → Clay} (h : ∀ i, Thinner (a i) (b i)) :
    Thinner (Clay.sigma a) (Clay.sigma b) := by
  constructor
  · simpa [Clay.sigma_number] using Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).number
  · simpa [Clay.sigma_size] using Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).size
  · intro x hx
    rw [Clay.mem_sites_sigma] at hx ⊢
    exact hx.imp_right (Exists.imp fun i k => (h i).sites k)

variable [OperatorBounds]

private lemma env {I : Type} (p : I → OldUnits X) {s : Finset I} (h : s.Nonempty) :
    ∃ Y : Frame ι, ∃ q, Funded F.C.mood X.bulk Y q ∧
      ∀ a ∈ s, ∀ i, Thinner ((p a).p i).clay (q i).clay := by
  induction h using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨_,_,(p a).fund,?_⟩
    intro b hb
    obtain rfl := Finset.mem_singleton.mp hb
    exact fun i => same _
  | cons a s _ _ ih =>
    obtain ⟨Y,q,h,f⟩ := ih
    refine ⟨_,_,(p a).fund.sum h,?_⟩
    intro b hb i
    rcases Finset.mem_cons.mp hb with rfl|hb
    · exact (duo ..).1
    exact via (f b hb i) (duo ..).2

open Batch

public lemma Tune.ne (t : Tune A X) : Nonempty (Fin t.count) := by
  obtain ⟨i,_⟩ := (Filter.eventually_true (f := (F.b.U : Filter ι))).exists
  exact ⟨t.menu i Classical.ofNonempty⟩

public lemma tune_budget (t : Tune A X) :
    (Brief F A → Fund (A ◇ X) t.play.stack) ∧
    (Loose F A → Admissible (A ◇ X) t.play.stack) ∧
    ∀ j, Fund X (t.play.diagonal j) := by
  have := t.ne
  obtain ⟨Y,q,h,f⟩ := env t.ink Finset.univ_nonempty
  have th i : Thinner (t.play.stack i).clay (Run.fold (Run.copies A q) i).clay :=
    many fun l => f _ (Finset.mem_univ (t.menu i l)) _
  have c : X.bulk * A.bulk = A.bulk * X.bulk := by
    ext i; exact mul_comm (X.bulk i) _
  refine ⟨?_, ?_, fun j => Thinner.budget
    (fun i => f _ (Finset.mem_univ (t.menu i (j i))) _) h⟩
  · rintro ⟨M,k,hM,hk⟩
    have g := h.copies A.toReg hM hk
    rw [c, ← Reg.bulk_prod] at g
    exact Thinner.budget th g
  · intro hl
    have g := (h.tray (fun _ => ⟨fun _ => InMat.top, InMat.top⟩)).copies A.toReg hl
    rw [c, ← Reg.bulk_prod] at g
    exact ⟨Thinner.fits th g.clay (fun _ _ => InMat.top), fun _ => InMat.top⟩

public lemma tune_funding (t : Tune A X) (hb : Brief F A) :
    Fund (A ◇ X) t.play.stack ∧
    ∀ j, Fund X (t.play.diagonal j) :=
  ⟨(tune_budget t).1 hb, (tune_budget t).2.2⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
