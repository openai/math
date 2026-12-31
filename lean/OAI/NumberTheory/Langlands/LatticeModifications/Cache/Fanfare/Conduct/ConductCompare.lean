module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Mallet

/-! # Unique conduct extension -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
variable {h : Perch x U F G m}
variable {M : Type} {t : Trolley h M} {q : h.tY.Packet}
variable [Years.SummerLaw] [Shuttle.TicketLaw]

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

namespace Conduct

variable (k : Festive h)

variable {L L' : h.seed ⥤ h.X.Obj}
  (a : Conduct t q L) (b : Conduct t q L')

def via (v) : L.obj v ≅ L'.obj v :=
  a.iso v ≪≫ (b.iso v).symm

omit [Years.SummerLaw] [Shuttle.TicketLaw] in
lemma agree (v) : a.iso v = a.via b v ≪≫ b.iso v := by
  rw [via, Iso.trans_assoc]
  simp

set_option backward.isDefEq.respectTransparency.types false in
omit [Years.SummerLaw] [Shuttle.TicketLaw] in
lemma agree_move {v w} (e : h.Edge v w) :
    L.map (Shuttle.catchEdge v w e) ≫ (a.via b w).hom =
      (a.via b v).hom ≫ L'.map (Shuttle.catchEdge v w e) := by
  obtain ⟨⟨f,_⟩, hf, u⟩ := a.move e
  obtain ⟨⟨g,_⟩, hg, v'⟩ := b.move e
  cases show g = f from hg.trans hf.symm
  rw [a.agree b w, a.agree b v, Iso.trans_hom, Iso.trans_hom] at u
  rw [← cancel_mono (b.iso w).hom, Category.assoc, u, Category.assoc,
    Category.assoc, v']
  rfl

def join [L.Additive] [L'.Additive] : L ≅ L' :=
  NatIso.ofComponents (a.via b) (fun f => by
    apply k.hinged.naturality
    exact a.agree_move b)

variable [MoritaLaw]

include k

lemma lift {P Q : Enh h.R h.X}
    (a : Conduct t q (h.run ⋙ P.h)) (b : Conduct t q (h.run ⋙ Q.h)) :
    ∃ i : P ≅ Q, ∀ v, (a.iso v).hom = atV i.hom (h.run.obj v) ≫ (b.iso v).hom := by
  obtain ⟨i, r⟩ := (cpx.control h.X).lift_iso
    (fun v w => (k.X.noNeg _ _).of_iso (a.iso v).symm (b.iso w).symm) (join k a b)
  refine ⟨i, fun v => ?_⟩
  rw [r v]
  exact congrArg Iso.hom (a.agree b v)

end Conduct

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
