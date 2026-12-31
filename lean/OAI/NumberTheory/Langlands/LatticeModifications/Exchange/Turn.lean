module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Flaring
public import OAI.NumberTheory.Langlands.GapBound
import OAI.NumberTheory.Langlands.AFBasic

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Pair
open scoped Ac

section
variable {S : Ac} [Tensor S]

private abbrev turn (B X Y : S) :=
  X ◁ₐ (tBraid B Y).hom ≫ₐ (tAssoc X Y B).inv

private theorem turn_cross (B X Y : S) :
    (cross B X Y).hom ≫ₐ turn B X Y = (tBraid B (X ⊗ₒ Y)).hom := by
  have h := congrArg (fun f => (tAssoc B X Y).inv ≫ₐ f ≫ₐ (tAssoc X Y B).inv)
    (tHexagon B X Y)
  simp only [Mor.seq_assoc, IsoA.hom_inv, IsoA.inv_hom_seq, Mor.seq_aid] at h
  change (_ ≫ₐ (_ ≫ₐ _)) ≫ₐ (_ ≫ₐ _) = _
  rw [Mor.seq_assoc, Mor.seq_assoc]
  exact h.symm

private theorem turn_pull [Abel S] {B X Y : S} (K : Sb (X ⊗ₒ Y)) :
    amp B K = (turn B X Y).pull ((tRight B).sub K) := by
  apply (cross B X Y).hom_epic.pull_injective
  rw [amp, (cross B X Y).hom_monic.pull_push, ← Mor.seq_pull, turn_cross]
  let e : AI (tLeft B) (tRight B) := ⟨_,fun f => tBraid_nat (aid B) f⟩
  exact (e.pull_sub K).symm
end

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M : Type}
  {y x : Hall S}
  (d : Deal y x M)

abbrev wrap {i : x.ix} (v : Valve (x.wire i)) : Gate i :=
  ⟨v.source, v.battery, v.feed ≫ₐ (tBraid v.battery (x.wire i)).inv⟩

theorem wrap_short {i : x.ix} (v : Valve (x.wire i)) (j : y.ix) (a : M) :
    shortage d j (wrap v) a = rk ((y.wire j ◁ₐ v.feed ≫ₐ (tAssoc ..).inv).pull
      ((tRight v.battery).sub (d.ker j i a))) := by
  unfold shortage
  rw [turn_pull, ← Mor.seq_pull]
  show rk (((_ ◁ₐ (_ ≫ₐ _)) ≫ₐ (_ ◁ₐ _ ≫ₐ _)).pull _) = _
  rw [← Mor.seq_assoc, ← wl_seq, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

theorem flaring [GeneralizedBooleanAlgebra M] [TensorMeasured S] [ThickValveAPI.{0,0}]
    (many : ∀ z : ℝ, 0 ≤ z → ∃ X, len S X = z) (supply : Spigot.Supply (len S)) :
    Flaring d := by
  intro size z i
  obtain ⟨A,ha⟩ := many _ z
  obtain h | h := z.eq_or_lt
  · subst h
    obtain ⟨e,he⟩ := many _ zero_le_one
    let g : Gate i := ⟨A,e,0⟩
    refine ⟨g, he, ha, fun j _ _ nn _ => ?_⟩
    apply ((len S).sb_le _).trans
    change len S (y.wire j ⊗ₒ A) ≤ _
    simpa only [len_tObj, ha, mul_zero]
  · obtain ⟨B,hb⟩ := many _ (inv_nonneg.mpr z)
    obtain ⟨w,hw⟩ := supply (x.wire i ⊗ₒ B)
    refine ⟨wrap (thickValve A B w), thickValve_rank_battery .of_measured h ha hb hw,
      thickValve_rank_source .of_measured ha hw, fun _ _ _ _ g => ?_⟩
    rw [wrap_short]
    exact g.drip h ha hb hw

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
