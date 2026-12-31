module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Harmony
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Port
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk

/-! Assembling the positive coupons. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
  Nick.post DGCat.Obj.post DGCat.Obj.comp

lemma morning [MoritaLaw] (c : Clear t) (u : t.Rented) (g : Tollgate t)
    (d : ∀ D : Stand.Gleaner x U m, D.Good 1 → Relay t D) :
    Day t := by
  classical
  obtain ⟨D, dl⟩ := c.existsLight
  have existsStamp (q : h.tY.Packet) :
      ∃ a, ∀ p : t.HotY q, Nonempty (StampX (t := t) ⟨q,p⟩ a) := by
    by_cases p : t.HotY q
    · obtain ⟨a,h⟩ := g.open c u ⟨q,p⟩
      exact ⟨a, fun _ => h⟩
    exact ⟨Trolley.blank M h.R h.X, fun a => (p a).elim⟩
  choose b hb using existsStamp
  let n (q : Tint t) := b q.1
  choose r a using fun p : Gilt t => u.Y p.s p.x p.ok
  obtain ⟨y,hy⟩ := (d D dl.mint).moor (r := r) (n := n) (fun p => (a p).some)
    (fun q => (hb _ q.2).some) c
  have v : Nonempty (t.Voucher t.hull) :=
    Classical.epsilon_spec (p := fun z => Nonempty (t.Voucher z))
      ⟨⟨y,b⟩, (stamp_iff t _).mpr ⟨hy, fun q => hb _ q.2⟩⟩
  refine ⟨c,v,?_⟩
  intro D g q p

  obtain ⟨⟨sy⟩, sx⟩ := (stamp_iff t _).mp v
  obtain ⟨iso⟩ := (d D g).united c (sx ⟨q,p⟩).some sy
  have e : DMap.mk (seeEnh h D q) = h.glanceY D ≫ (h.tY.atPacket _ q).arr := by
    rw [seeEnh, DMap.mk_comp, DMap.mk_rep]; rfl
  unfold RawSync
  refine ⟨iso.symm ≪≫ t.hull.S.postChange (DMap.isoOfEq ?_)⟩
  rw [← DMap.diag_mk, ← DMap.diag_mk, DMap.mk_rep, e]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
