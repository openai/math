module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Look

import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Hallway
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Rank actors ready for literal recipes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open scoped Ac
open Supply Costume Dust Needle Couture

set_option autoImplicit false

private lemma seen {B : Bench} {H : Heart} (e : B.Eye H) {X Y Z : B.N}
    {i : Mor X Y} {r : Mor Y X} {d : Mor Y Z}
    (s : i ≫ₐ r = aid _) (zero : i ≫ₐ d = 0)
    (full : ∀ {A} (f : Mor A (e.eval Y)), f ≫ₐ e.eval.map d = 0 →
      f ≫ₐ e.eval.map (r ≫ₐ i) = f) :
    e.toll.rank X = e.toll.loss d := by
  have m : (e.eval.map i).Monic := by
    apply Mor.Monic.of_seq (g := e.eval.map r)
    rw [← e.eval.map_seq,s,e.eval.map_aid]
    exact (IsoA.refl _).hom_monic
  have a : ExactA (e.eval.map i) (e.eval.map d) := by
    refine ExactA.iff_range.mpr (le_antisymm (Mor.range_le_ker_iff.mpr ?_) ?_)
    · rw [← e.eval.map_seq,zero,e.eval.map_zero]
    rw [← Sb.range_incl (e.eval.map d).ker,
      ← full _ (e.eval.map d).ker_incl_seq,e.eval.map_seq,← Mor.seq_assoc]
    exact Mor.range_seq_le _ _
  rw [Cost.loss,e.toll_rank,e.toll_rank,← e.tariff_eval,← e.tariff_eval Y,
    ← e.tariff.rk_add a, e.tariff.rk_monic m]
  exact eq_sub_of_add_eq rfl

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {W : WireSys B.N} {h : Hallway M g}

theorem tall [Reamp.{0}] {d : RankDress W.op M}
    (r : g.Ready) (k : h.Keyed (h.look d)) :
    Tall (h.actor (h.look d)) (h.look d).v := by
  have ready := k.key.shiny.toReady
  refine ⟨ready,?_,?_⟩
  · have : d.center.Sound := d.sound
    exact ⟨(d.armor.backlit ()).rich,d.prepared.faithful,
      d.center.essSurj,Stock.Sound.split (W := d.center),d.armor.spread,ready.rank,by
        intro Y
        obtain ⟨X,rfl⟩ := d.expand_bijective.2 Y
        exact ⟨X,⟨.refl _⟩⟩⟩
  · intro a s c hc
    have rc := TokensMS.top r k s
    exact seen _ (rc.valid.split hc) (rc.valid.complex hc)
      (fun f z => rc.solution c hc f z)

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
