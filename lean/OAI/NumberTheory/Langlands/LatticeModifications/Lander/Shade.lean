module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Run
import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust

/-!
# The full ground transfers through narrow shade
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Lander
open Supply Costume Emission Filter PIT
open scoped Ac

section

variable {B : Bench} {p q : Lamp B} {S : p.Shade q}

lemma short_eq (h : S.Sound) {X Y} (f : B.Arr X Y) :
    p.short f = q.short f := by
  have map {X Y} (g : Mor X Y) :
      p.factor * (len _).rk (S.incl.map g) = q.factor * (len _).rk g := by
    rw [← g.factor_incl,AF.map_seq,
      Length.rk_epic_seq _ (h.exact.map_epic g.factor_epic),
      Length.rk_monic _ (h.exact.map_monic g.range.incl_monic),
      Length.rk_epic_seq _ g.factor_epic, Length.rk_monic _ g.range.incl_monic,
      h.length]
  unfold Lamp.short
  have w : (len _).rk (p.eye.map f ≫ₐ (p.deep _).proj) =
      (len _).rk (p.eye.map f ≫ₐ S.reduce Y) := by
    rw [Length.rk_eq_quot_ker, Length.rk_eq_quot_ker,
      Mor.ker_seq, Sb.ker_proj, Mor.ker_seq, h.ker]
  rw [w,h.natural, Length.rk_epic_seq _ (h.epic _), map, Length.rk_seq_monic]
  rw [Mor.monic_iff_ker, Sb.ker_proj, Lamp.deep, h.zero, Mor.range_zero]

lemma unit_eq (h : S.Sound) : p.unit = q.unit := by
  have e (p : Lamp B) : p.short (aid (B.F (tUnit _))) = p.unit := by
    rw [Lamp.short, Bench.Eye.map_aid, Mor.aid_seq, Length.rk_proj]
    rfl
  rw [← e, ← e, short_eq h]

lemma cost_eq (h : S.Sound) : p.cost = q.cost := by
  unfold Lamp.cost
  simp only [short_eq h,unit_eq h]

lemma tick (a : Scalar p.C) (compat : p.Compatible a)
    {f : Mor (tUnit B.N) (tUnit B.N)}
    (t : p.eval.map f = a.app (p.eval _)) (X : B.N) :
    p.eval.map ((tLUnit X).inv ≫ₐ f ▷ₐ X ≫ₐ (tLUnit X).hom) =
      a.app (p.eval X) := by
  rw [AF.map_seq, AF.map_seq]
  have nat {A B : p.C} (g : Mor A B) : a.app _ ≫ₐ g = g ≫ₐ a.app _ := (a.natural g).symm
  rw [← p.eye.active.wr_passive, t, ← compat (tUnit _) X, nat, ← Mor.seq_assoc, ← AF.map_seq,
    IsoA.inv_hom, AF.map_aid, Mor.aid_seq]

end

variable {I : Type} {U : UFrame I} {K : Ac.{0}} [Tensor K]
  {E : Costumer K} {T : Theme I} {a : Run E T}

lemma paid_aboard
    (shade : ∀ i, ∃ S : (a.pay i).lamp.Shade (a.years i).lamp, S.Sound)
    (full : ∀ i, (a.pay i).lamp.Full)
    (unit : ∀ i, (a.pay i).lamp.unit = 1)
    {p s d f m} (age : a.years.Age U p s d f m) :
    Aboard (m.station U f) (a.paid m).lamp where
  toAdjusted := Theme.Records.adjusted age.decks
  furnished i := (full i).toFurnished
  bound := ⟨1,.of_forall fun i => (unit i).le⟩
  full := full
  positive := by
    have eq : (fun i => ((a.paid m).lamp i).cost) =
        (fun i => (a.years.lamp m i).cost) :=
      funext fun i => cost_eq (shade i).choose_spec
    rw [eq]
    exact age.bright

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
