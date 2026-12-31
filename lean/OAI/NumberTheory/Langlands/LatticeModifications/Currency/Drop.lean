module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Lodge
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.AcReassociation

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open CategoryTheory.Langlands

open Pair
open scoped Ac

/-!
# Realized cuts under restriction

A restriction of an active stage, with gauges and a sparse list of atoms,
admits battery insertion. Pulses then transport contact data, including
positive lifts.
-/

set_option backward.isDefEq.lazyProjDelta false

variable {S T : Ac.{0}} [Tensor S] [Abel S] [Measured S]
    [Tensor T] [Abel T] [Measured T] {p : Tax S T} {M : Type}
    {x : Hall T} {y : Hall T} {l : Lodge p x} {m : Lodge p y}

namespace Tax

variable (p : Tax S T)

lemma liftCut_pull {a b c d : S} (f : Mor a b) (g : Mor c d) (U : Sb (b ⊗ₒ d)) :
    p.liftCut ((f ⊗ₐ g).pull U) = (p.map f ⊗ₐ p.map g).pull (p.liftCut U) := by
  rw [liftCut, liftCut, p.scale.exact.sub_pull, ← Mor.seq_pull, ← Mor.seq_pull, p.mul_nat]

private lemma cross_map (a b c : S) :
    p a ◁ₐ (p.mul b c).hom ≫ₐ (p.mul a _).hom ≫ₐ p.map (cross a b c).hom =
      (cross (p a) (p b) (p c)).hom ≫ₐ p b ◁ₐ (p.mul a c).hom ≫ₐ (p.mul b _).hom := by
  apply (tAssoc (p a) (p b) (p c)).hom_isIso.cancel_left.mp
  rw [← raₐ% p.assoc, ← AF.map_seq, cross_hom, IsoA.hom_inv_seq,
    cross_hom, Mor.seq_assoc (tAssoc _ _ _).inv, IsoA.hom_inv_seq,
    Mor.seq_assoc, ← p.assoc]
  rw [AF.map_seq, ← raₐ% p.mul_nat_right,
    ← Mor.seq_assoc, ← wr_seq, p.braid, wr_seq, Mor.seq_assoc]

variable [TensorExact S] [TensorExact T]

lemma mul_pull (a : S) {b} (U : Sb b) :
    (p.mul a b).hom.pull (p.sub ((tLeft a).sub U)) =
      (tLeft (p a)).sub (p.sub U) := by
  obtain ⟨_, f, rfl⟩ := U.exists_range
  rw [left_range, p.scale.exact.sub_range, p.scale.exact.sub_range, left_range]
  exact square_pull_range (p.mul _ _) (p.mul a b) (p.mul_nat_left a f)

lemma liftCut_amp (B : S) {a b} (U : Sb (a ⊗ₒ b)) :
    (p a ◁ₐ (p.mul B b).hom).pull (p.liftCut (amp B U)) =
      amp (p B) (p.liftCut U) := by
  rw [amp_eq, amp_eq, liftCut, p.scale.exact.sub_pull, ← Mor.seq_pull, ← Mor.seq_pull,
    Mor.seq_assoc, p.cross_map, Mor.seq_pull, Mor.seq_pull, p.mul_pull, ← left_pull]
  rfl

end Tax

section Cuts

variable {h : House T} (i : Atom h)

private lemma kst_push (ex : h.real.Exact) {a b} (f : Mor a b) (U : Sb (i.wire ⊗ₒ a)) :
    (i.view.map (h.w.map f)).push (kst i U) =
      kst i ((i.wire ◁ₐ f).push U) := by
  rw [kst, kst, ex.sub_push, ← Mor.seq_push, ← Mor.seq_push]
  exact congrArg (fun g => Mor.push g (h.real.sub U)) (i.compare.natural f).symm

/-- Reread insertion after the comparison iso. -/
private lemma kst_insert_iff (B a hb) (U : Sb (i.wire ⊗ₒ a)) :
    ((i.move B a hb).hom.push (h.real.sub (amp B U)) = h.real.sub U) ↔
      (i.view.map (h.insert B a hb).hom).push (kst i (amp B U)) = kst i U := by
  rw [← (i.run a).hom_monic.push_injective.eq_iff, ← Mor.seq_push]
  change (((_ ≫ₐ _ ≫ₐ (i.run a).inv) ≫ₐ _).push _ = _) ↔ _
  rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, Mor.seq_push]
  rfl

lemma kst_insert (hi : i.Good) (B a hb) (U : Sb (i.wire ⊗ₒ a)) :
    (i.view.map (h.insert B a hb).hom).push (kst i (amp B U)) = kst i U :=
  (kst_insert_iff i B a hb U).mp (hi.insert ..)

end Cuts

namespace Lodge

variable (l : Lodge p x)

private lemma run_eq (i : l.ix) (a : S) :
    ((l.down.atom i).run a).hom =
      x.real.map (p.mul (l.wire i) a).inv ≫ₐ ((l.up.atom i).run (p a)).hom := rfl

private lemma kst_eq (h : l.up.Good) (i : l.ix) {a} (U : Sb (l.wire i ⊗ₒ a)) :
    kst (l.down.atom i) U = kst (l.up.atom i) (p.liftCut U) := by
  rw [kst, kst, run_eq, Tax.liftCut, IsoA.pull_eq_push,
    h.scale.exact.sub_push, Mor.seq_push]
  erw [p.scale.exact.seq_sub x.real U]

variable [TensorExact S] [TensorExact T]

/-- To insert a unit-length battery downstairs, use the insertion test on
the lifted cut upstairs. The cut identities (`kst_eq`, `liftCut_amp`) take
care of coherence here. -/
theorem good (h : l.up.Good) : l.down.Good := by
  refine ⟨p.scale.seq_one h.scale, fun i => ⟨fun a => (h.atom i).pos (p a), ?_⟩⟩
  intro B a hb U
  rw [kst_insert_iff, kst_eq _ h, kst_eq _ h]
  let hb' : len T (p B) = 1 := (p.scale.len_eq B).trans hb
  let j := l.up.atom i
  change (j.view.map (x.w.map (p.mul B a).inv ≫ₐ (x.insert _ _ hb').hom)).push _ = _
  rw [AF.map_seq, Mor.seq_push, kst_push _ h.scale.exact]
  have eq : (j.wire ◁ₐ (p.mul B a).inv).push (p.liftCut (amp B U)) =
      amp (p B) (p.liftCut U) := by
    rw [← p.liftCut_amp]
    exact (((tLeft j.wire).iso (p.mul B a)).pull_eq_push _).symm
  rw [eq]
  exact kst_insert j (h.atom i) ..

theorem goodBooth (h : l.up.Good) (g : Booth l.down)
    (hg : (l.loft g).Good) : g.Good := by
  refine g.good (l.good h) hg.projects (fun a t k => ?_)
  have nat {u v} (f : Mor u v) :
      (p.mul u a).inv ≫ₐ p.map f ▷ₐ p a =
        p.map (f ▷ₐ a) ≫ₐ (p.mul v a).inv := by
    apply (p.mul u a).hom_isIso.cancel_left.mp
    rw [IsoA.hom_inv_seq, ← Mor.seq_assoc, ← p.mul_nat_right, Mor.seq_assoc,
      IsoA.hom_inv, Mor.seq_aid]
  have edge := hg.edge (p a) t k
  rw [run_eq, run_eq, Mor.seq_assoc]
  erw [edge]
  change x.real.map _ ≫ₐ x.real.map (p.map (g.edge t k) ▷ₐ p a) ≫ₐ _ =
    x.real.map (p.map (g.edge t k ▷ₐ a)) ≫ₐ x.real.map _ ≫ₐ _
  erw [← Mor.seq_assoc, ← AF.map_seq, nat, AF.map_seq, Mor.seq_assoc]
  rfl

end Lodge

namespace Pulse

variable {D : Deal x y M} {d : Deal l.down m.down M} {rot : Spin x m}

lemma cut (h : Pulse l m D d rot) (hx : l.up.Good) (i j ω) :
    ((x.view (l.idx i)).map (rot j).hom).push (kst (l.down.atom i) (d.ker i j ω)) =
      kst (x.atom (l.idx i)) (D.ker (l.idx i) (m.idx j) ω) := by
  rw [l.kst_eq hx, h.ker]

/-- Fiberwise comparison along the spin. -/
private def route (l : Lodge p x) (rot : Spin x m) (i j) :
    IsoA (l.down.real (l.wire i ⊗ₒ m.wire j))
      (x.real (x.wire (l.idx i) ⊗ₒ y.wire (m.idx j))) :=
  ((l.down.atom i).run _).trans
    (((x.view _).iso (rot j)).trans ((x.atom _).run _).symm)

private lemma pull (h : Pulse l m D d rot) (hx : l.up.Good) (i j ω) :
    l.down.real.sub (d.ker i j ω) =
      (route l rot i j).hom.pull (x.real.sub (D.ker (l.idx i) (m.idx j) ω)) := by
  apply (route l rot i j).hom_monic.push_injective
  rw [(route ..).hom_epic.push_pull]
  change (_ ≫ₐ _ ≫ₐ _).push _ = _
  rw [Mor.seq_push, Mor.seq_push]
  erw [h.cut hx]
  rw [kst, ← Mor.seq_push, IsoA.symm_hom, IsoA.hom_inv, Mor.aid_push]

variable [GeneralizedBooleanAlgebra M]

set_option backward.isDefEq.respectTransparency.types false in
theorem offered (h : Pulse l m D d rot) (hx : l.up.Good)
    {j : m.ix} {u : D.OfferAt (m.idx j)} {Ω : M}
    (hu : D.Offered Ω u) :
    d.Offered (j := j) Ω (spinOffer (j := j) rot u) := by
  refine ⟨fun i => hu.pos (l.idx i), fun i => ?_⟩
  rw [funext (h.mass i j)]
  refine recast_assembly_of (hu.assembly (l.idx i)) (route l rot i j) (.refl _)
    (h.pull hx i j) (fun a => ?_)
  change _ ≫ₐ (x.view (l.idx i)).map ((rot j).hom ≫ₐ _) =
    (_ ≫ₐ _ ≫ₐ _) ≫ₐ (_ ≫ₐ _) ≫ₐ aid _
  rw [AF.map_seq, Mor.seq_aid, Mor.seq_assoc, Mor.seq_assoc, IsoA.symm_hom, IsoA.inv_hom_seq]
  rfl

theorem lifts (h : Pulse l m D d rot) (hx : l.up.Good) (hD : D.Lifts) : d.Lifts := by
  intro j Ω
  obtain ⟨u, hu⟩ := hD (m.idx j) Ω
  exact ⟨_, h.offered hx hu⟩

theorem proper (h : Pulse l m D d rot) (hx : l.up.Good) (hD : D.Proper) : d.Proper := by
  have up : x.real.Scales 1 := hx.scale
  have down : l.down.real.Scales 1 := p.scale.seq_one up
  constructor
  · intro i j
    apply down.faithful_one.sub_injective
    rw [h.pull hx, hD.bot, AF.sub_top, AF.sub_top, Mor.pull_top]
  · intro i j a b
    apply down.faithful_one.sub_injective
    rw [down.exact.sub_inf, h.pull hx, h.pull hx, h.pull hx,
      hD.sup, up.exact.sub_inf, Mor.pull_inf]

end Pulse
end OAI.NumberTheory.Langlands.LatticeModifications.Currency
