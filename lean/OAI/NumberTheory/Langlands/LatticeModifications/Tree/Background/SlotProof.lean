module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background.Slot
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background.Packet
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
import OAI.NumberTheory.Langlands.Probe.Repaint
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Unary-slot boxes: proof
-/

public section

noncomputable section

-- Avoid expensive unification for DG representation categories.
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background

open _root_.CategoryTheory DG UpperHalfPlane Probe Licence

variable [ComparisonAPI] [PricingAPI] [RoofLaw]

/-- Forget to one projective probe, at no cost. -/
private theorem restrict {ι : Type} [Fintype ι] {d : ι → ℕ}
    {S : Test ι} {M : Metal} {Q} (c : Charter d S M Q)
    {l} (ll : Lines S l) :
    ∃ U : (S.Rep M.C).triCat ⥤ (cat ℚ d M.C).triCat,
      (∀ x X, Nonempty ((evalLines S M l x).obj X ≅ (tests ℚ d M.C x).obj (U.obj X))) ∧
      ∀ z ∈ upper, (Q z).Display (price d ⟨M.price, c.coeff.complete⟩ z) U := by
  obtain ⟨s, hl, -, ⟨a⟩⟩ := c.axis
  let u := a.arm.pre M.C
  have test x X : Nonempty ((evalLines S M l x).obj X ≅ (tests ℚ d M.C x).obj (u.h.obj X)) := by
    change Nonempty (X.h.obj (S.gen.obj (l x)) ≅ X.h.obj (a.arm.ob (corner d x)))
    rw [a.arm_ob]
    exact (c.tester.toRanked.iso
        ((ll x).2.trans ((a.label x).trans (hl x)).symm)
        ((ll x).1.trans (a.rank x).symm)).map X.h.mapIso
  exact ⟨u.h, test, fun _ =>
    (c.model ll).toView.display (model d ⟨_, c.coeff.complete⟩) u.h
      ⟨u.enh, ⟨eqToIso u.enh_h⟩⟩ (fun x X => .of_iso (test x X))⟩

variable [FundingAPI]

theorem slotTheorem_aux : SlotTheorem := by
  intro ι _ _ i d S M Q c C p F h T t cover
  let X := slot i p S M F t
  have ex j : TriCat.Exact (X.Γ j) :=
    (h (fun _ => Complex.I) (fun _ => by simp)).exact.comp (S.atPacket M.C _).exact
  choose s hs w using cover
  obtain ⟨U, test, disp⟩ := restrict c
    (l := fun x => t (s x)) (fun x => ⟨hs x, w x⟩)
  let P : {p : Price M.C.triCat // p.Complete} := ⟨_, c.coeff.complete⟩
  refine boxes_of_probe X ex i (model d P).toView (fun _ => funded d P)
    (F := F ⋙ U) (fun z => (h _ (fun _ => z.2)).trans (disp _ (fun _ => z.2))) ?_ ?_
  · exact fun x => ⟨s x, by simp only [w], fun A => ⟨(test x (F.obj A)).some.symm⟩⟩
  · intro j
    let x := S.label (t j)
    obtain ⟨n, hn⟩ := exists_nat_gt (S.rank (t j))
    refine ⟨x, n, rfl, (c.tester.rank_nonneg _).trans_lt hn, fun A => ?_⟩
    exact (packet c.tester.toRanked (w x).symm (hs x) hn.le (DGCat.Obj.exact (F.obj A))).iso
      (test x (F.obj A)).some

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background
