module

public import OAI.NumberTheory.Langlands.LatticeModifications.Blur
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! The unblur tape restores evaluation; any inbound tape staying in the focus set lifts. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Filter
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {F : AF N C} (A : Active F)
    {S T : Finset ℕ}

namespace Atom

variable (R : Graded N Grade) (x : Atom N Grade)

def refocus (S : Finset ℕ) : Mor ((x.blur R S).val R) (x.val R) :=
  R.join x.aux (add_sub_cancel (x.blur R S).g x.g)

lemma eval_unblur (S : Finset ℕ) :
    (x.unblur R A S).eval = F.map (x.refocus R S) := by
  unfold Ent.eval Car.act unblur refocus
  rw [Car.arr_mk, Active.wr_aid]
  exact Mor.aid_seq _

lemma refocus_iso (solo : R.SoloSlot) (d : Disjoint S T) (h : x.g.Stays (S ∪ T)) :
    (x.refocus R S).IsIso :=
  (tAssoc ..).hom_isIso.seq <| (tLeft _).map_isIso <|
    solo d.symm h.difference (Grade.stays_onSlots x.g S) _

lemma factor_unblur (solo : R.SoloSlot) (d : Disjoint S T) (h : x.g.Stays (S ∪ T))
    {y : Atom N Grade} (a : y.g.Stays S) (f : Ent R A y x) :
    ∃ g : Ent R A y (x.blur R S), g.seq (x.unblur R A S) = f := by
  have e : (x.blur R S).g - y.g + (x.g - (x.blur R S).g) = x.g - y.g := by
    rw [add_comm, sub_add_sub_cancel]
  have hi : ((x.unblur R A S).act e).IsIso := by
    unfold Car.act unblur
    rw [Car.arr_mk, Active.wr_aid, Mor.aid_seq]
    exact F.map_isIso <| (tAssoc ..).hom_isIso.seq <| (tLeft _).map_isIso <|
      solo d.symm h.difference ((Grade.stays_onSlots x.g S).sub a) _
  obtain ⟨k, _, hk⟩ := hi
  refine ⟨Car.mk (f.arr ≫ₐ k), Car.ext ?_⟩
  change (f.arr ≫ₐ k) ≫ₐ _ = _
  rw [Mor.seq_assoc, hk, Mor.seq_aid]

end Atom

lemma Pkt.factor_unblur (R : Graded N Grade) (solo : R.SoloSlot) (d : Disjoint S T)
    {p q : Pkt N Grade} (h : p.Stays (S ∪ T)) (a : q.Stays S) (f : Mat R A q p) :
    ∃ g : Mat R A q (p.blur R S), g.seq (p.unblur R A S) = f := by
  choose e eq using fun j k =>
    (p.term k).factor_unblur A R solo d (h k) (a j) (f.at j k)
  refine ⟨e, Mat.ext fun j k => ?_⟩
  unfold Pkt.unblur
  erw [Mat.seq_cols_at]
  exact eq j k

namespace PIT.Machine

variable {I : Type} (M : Machine I) (i : I) (p : Pkt (M.N i) Grade)

def refocus (S : Finset ℕ) : Mor (M.wire i (p.blur (M.R i) S)) (M.wire i p) :=
  bipro.map (fun j => (p.term j).refocus (M.R i) S)

lemma refocus_iso (solo : (M.R i).SoloSlot) (d : Disjoint S T) (h : p.Stays (S ∪ T)) :
    (M.refocus i p S).IsIso :=
  (bipro.iso fun j =>
    ((p.term j).refocus_iso (M.R i) solo d (h j)).iso).hom_isIso

lemma fire_unblur (S : Finset ℕ) :
    M.fire i (p.unblur (M.R i) (M.bench i).A S) = (M.bench i).F.map (M.refocus i p S) := by
  refine ((M.bench i).F.mapBipro (M.wireBipro i p)).ext_in fun j => ?_
  change _ ≫ₐ (M.bench i).F.map (M.off i p j) =
    _ ≫ₐ (M.bench i).F.map (M.off i p j)
  unfold Pkt.unblur
  rw [M.fire_cols_off, Atom.eval_unblur, ← AF.map_seq, ← AF.map_seq]
  exact congrArg (M.bench i).F.map
    (bipro.map_proj (fun j => (p.term j).refocus (M.R i) S) j).symm

variable {M} {U : UFrame I} {a b : Batch M.N}

lemma SoloSlot.map_unblur (solo : M.SoloSlot U) (d : Disjoint S T)
    (h : a.Stays U (S ∪ T)) (p : Lamps M) :
    ∀ᶠ i in U.f, ((M.unblur S a).map p i).IsIso := by
  filter_upwards [solo, h] with i si hi
  apply (p i).eye.view.map_isIso
  change (M.fire i ((a i).unblur _ _ S)).IsIso
  rw [M.fire_unblur]
  exact (M.bench i).F.map_isIso (M.refocus_iso i _ si d hi)

lemma SoloSlot.factor_unblur (solo : M.SoloSlot U) (d : Disjoint S T)
    (h : a.Stays U (S ∪ T)) (k : b.Stays U S) (f : Tape M b a) :
    ∃ g : Tape M b (M.blur S a), ∀ᶠ i in U.f, (g i).seq (M.unblur S a i) = f i := by
  choose! g eq using fun i (si : (M.R i).SoloSlot)
    (hi : (a i).Stays (S ∪ T)) (ki : (b i).Stays S) =>
    Pkt.factor_unblur _ _ si d hi ki (f i)
  exact ⟨g, (Eventually.and solo (Eventually.and h k)).mono
    (fun i x => eq i x.1 x.2.1 x.2.2)⟩

end PIT.Machine
end OAI.NumberTheory.Langlands.LatticeModifications
