module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Kernel
public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Key
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Watch
import OAI.NumberTheory.Langlands.MeterBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Watch excess bound
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {B : Bench} {H : Heart} (e : B.Eye H)

-- MeterBasic inequalities here need no module-power assumption.
private lemma loss {X Y : B.N} (f : Mor X Y) :
    e.toll.loss f = e.tariff (e.eval X) - e.tariff.rk (e.eval.map f) := by
  rw [e.tariff_eval]; rfl

private lemma lift {X Y Z T : B.N} (u : Mor X Y) (w : Mor X Z)
    (p : Mor Z T) (q : Mor Y T) (sq : w ≫ₐ p = u ≫ₐ q) :
    e.toll.loss u ≤ e.toll.loss (bip.lift u w) + e.toll.loss p := by
  let f := bip.lift u w
  let g := bip.lift (aid Y) q
  let h := bip.map (aid Y) p
  have m : e.eval.map f ≫ₐ e.eval.map h = e.eval.map u ≫ₐ e.eval.map g := by
    rw [← AF.map_seq,← AF.map_seq]
    congr 1
    apply bip.ext_in <;> simp [f,g,h,sq]
  have k : e.toll.loss h = e.toll.loss p := by
    rw [loss,loss]
    unfold h
    rw [e.tariff.iso (e.eval.bipIso Y Z),Length.bip,
      e.tariff.rk_iso_square (e.eval.bipIso_natural _ _),Length.rk_map,
      AF.map_aid,Length.rk_aid,add_sub_add_left_eq_sub]
  rw [← k,loss,loss,loss]
  have a := e.tariff.le_rk_seq_add (e.eval.map f) (e.eval.map h)
  rw [m] at a
  linarith only [a,e.tariff.rk_seq_le_left (e.eval.map u) (e.eval.map g)]

private lemma sum_loss {ι : Type} [Fintype ι] {X Y : ι → B.N}
    (p : ∀ j, Mor (X j) (Y j)) :
    e.toll.loss (bipro.map p) = ∑ j, e.toll.loss (p j) := by
  simp_rw [loss]
  rw [e.tariff.iso (e.eval.biproIso X),Length.apply_bipro,
    e.tariff.rk_iso_square (e.eval.biproIso_natural _),Length.rk_bipro_map,
    Finset.sum_sub_distrib]

variable {α : Type} [DecidableEq α]

set_option backward.isDefEq.respectTransparency.types false in
lemma Key.overrun {m : Mill B.N α} {F} {k : Key m}
    (hk : k.Good F) {c : Cell α} (hc : c.Fits F) :
    (m.cell c).null e.toll ≤
      e.toll.loss (k.test c) + ∑ a, e.toll.loss ((m.cell c).leg a false) := by
  simpa only [surcharge,sum_loss] using!
    lift e _ _ _ _ (k.gate c hc hk)

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
