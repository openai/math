module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card.Square
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Comparison.Compare0
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.CategoryTheory.Langlands.ProlongationEmbedding
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Transport jets along a change of geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope FundamentalCurve CategoryTheory.Langlands.Prolongation
variable [Serre.Available.{0}] {C : Ac.{0}} [Tensor C]
  {S S' : Scope C} {R R' : Arith} {P : S.Paint R} {P' : S'.Paint R'}
  {t : CohomTape C} {p : Nat.Primes} {m : ℝ} {X : C}

namespace Site.Link
variable {V : Site P t} {W : Site P' t} (L : V.Link W)

abbrev g := mapT L.e.f L.e.scales

def z : AI (V.up.toAF.seq L.g.toAF) W.up.toAF :=
  ((incTIso _ L.e.scales).toAI.pre V.s.wire.toAF).trans (L.e.iso.toAI.post (inc W.s.H))

theorem z_hom (A) :
    (L.z.app A).hom = ((incTIso _ L.e.scales).app (V.s.wire A)).hom ≫ₐ
      (inc W.s.H).map (L.e.iso.app A).hom := rfl

end Site.Link

namespace Site

theorem Adds.recognize {V W : Site P t} (h : V.Adds W) {F : AF R.C C}
    (i : AI (F.seq V.up.toAF) V.mid) : Nonempty (AI (F.seq W.up.toAF) W.mid) := by
  obtain ⟨L, ⟨χ⟩⟩ := h
  exact ⟨(L.z.symm.pre F).trans <| (i.post L.g.toAF).trans <|
    ((L.cmp.η0 0).pre V.F.c).trans (χ.post (W.c.H0 0))⟩

end Site

namespace Card.Link
variable {K : Card P t p m} {K' : Card P' t p m} {f : BasedTMap P.F P'.F} {j : S.Shift S'}
  (L : K.Link K' f j)

private def seat (A : C) :=
  (L.e.over.app (K.s.wire A)).hom ≫ₐ K'.s.i.map (L.e.iso.app A).hom

private theorem seat_comm (A : C) :
    L.h.c.map (K.seatIso.app A).hom ≫ₐ (L.χ.app _).hom ≫ₐ K'.F.c.map (f.ciso A).hom =
      L.seat A ≫ₐ (K'.seatIso.app A).hom := by
  rw [K.seatIso_hom, K'.seatIso_hom, seat, Mor.seq_assoc]
  apply (K'.F.ciso A).hom_monic.cancel.mp
  simp only [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  erw [L.e.comm, L.comm, ← raₐ% AF.map_seq, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

private theorem mul (A B) :
    L.e.f.map (K.s.wire.mul A B).inv ≫ₐ (L.e.f.mul _ _).inv ≫ₐ
      (L.e.iso.app A).hom ⊗ₐ (L.e.iso.app B).hom =
    (L.e.iso.app (A ⊗ₒ B)).hom ≫ₐ (K'.s.wire.mul A B).inv := by
  rw [← Mor.seq_assoc]
  exact (IsoA.inv_natural (L.e.iso.mul A B).symm).symm

private theorem labelled (A) :
    L.g.map (K.label A) ≫ₐ ((L.cmp.η0 m).app _).hom ≫ₐ (K'.c.H0 m).map (L.seat A) =
    (L.z.app _).hom ≫ₐ K'.label A := by
  erw [label, label, Site.Link.z_hom, seat, raₐ% AF.map_seq, AF.map_seq]
  erw [raₐ% L.cmp.read K.good K'.good K.pos (K.s.wire A),
    ← K'.good.read_natural K'.pos (L.e.iso.app A).hom,
    raₐ% (incTIso _ L.e.scales).natural (K.s.wire.mul _ _).inv]
  erw [← raₐ% (inc _).map_seq (_ ≫ₐ _), Mor.seq_assoc, wr_seq_wl,
    ← raₐ% (inc _).map_seq, L.mul, raₐ% AF.map_seq]
  rfl

private theorem shift (a : Sb (K.up X)) :
    K'.stamp ((L.z.app X).hom.push (L.g.sub a)) = j.cut (K.stamp a) := by
  obtain ⟨B,w,rfl⟩ := K.find a
  have ex : L.g.Exact := map_exact _ L.e.scales
  rw [ex.sub_range, ← Mor.range_seq, Site.Link.z_hom]
  erw [raₐ% (incTIso _ L.e.scales).natural w]
  rw [Mor.range_seq, IsoA.hom_epic _ |>.range, Mor.push_top]
  change K'.stamp ((inc _).map _ ≫ₐ _).range = _
  rw [← AF.map_seq, K'.signed_range, K.signed_range, Mor.range_seq,
    ← L.e.scales.exact.sub_range, L.sends]

include L in
theorem joins : K.store.Joins K'.store j f := by
  obtain ⟨b,r⟩ := square L.χ (L.ideal.compare L.h.exactC) L.cmp.η0
    (L.cmp.rad0 (by trivial) K.pos.le)
  have ex : L.g.Exact := map_exact _ L.e.scales
  let h : K.store.Hinge K'.store f.c := ⟨_,ex,b⟩
  refine ⟨h, ?_⟩
  intro X a
  have e : (L.g.iso (K.meet X)).hom ≫ₐ (h.follow (f.ciso X)).hom =
      (L.z.app _).hom ≫ₐ (K'.meet X).hom :=
    r _ _ _ (L.seat_comm X) (L.labelled X)
  change K'.enter ((h.follow _).hom.push (L.g.sub a)) = j.cut (K.enter a)
  rw [enter, ← Mor.seq_push, IsoA.inv_natural e.symm, AF.iso_inv, Mor.seq_push, ← ex.sub_push,
    L.shift]
  rfl

end Card.Link

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
