module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Sap.Scent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Bloom

/-!
# Cost of the canopy cut

Product of the Hasse sections for a coated family over a principal
test. By the wire bill identity and its change under coating, exactly
this sum descends. This also proves the quotient version needed to
budget det.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

open AG Space _root_.CategoryTheory Hasse
open scoped TensorProduct
open canopy Cable

variable {R : Roster} {S : Shape R} {X : Space R.k} {G : GD X}
  {l : ℕ} {f : X ⟶ S.atlas l} {F : G.Map (S.gd l) f}
  {n : ℕ} {E : Type} {e : E}
  {t : Stem S} {hl : 1 ≤ (l:ℕ∞)}

namespace Sap

variable {s : Sap F n E} {x : X.Pt}

lemma Scent.principal {L : (s.z.socket.system e).Lat} (q : s.Scent L)
    (hx : G.PrincipalPoint x) :
    EPicR.Shade (RealCoeff.ratIn (honey (s.action e) L))
      (ptMap (down f) ⁻¹' {z | q.sig z = q.sig x}) := by
  rw [show ptMap (down f) ⁻¹' _ = {z | q.nectar.sig z = q.sig x} by
    ext; simp [q.down_eq]]
  refine q.nectar.shade _ fun z => ?_
  rw [← q.down_eq]
  exact (hx (q.closed (q.sig x)) (q.stable (Set.Iic _)) (le_refl (q.sig x))).symm.subset
    (Set.mem_univ _)

variable [Fintype E]

lemma honey_total :
    (∑ e, honey (s.action e) (s.std e)) = s.z.bill := by
  simp only [honey,s.back_std,← Finset.smul_sum]; rfl

lemma perfume [PerfectLocal R.p (canopy f)]
    {L : ∀ e, (s.z.socket.system e).Lat} (q : ∀ e, s.Scent (L e))
    (hx : G.PrincipalPoint x) (c : ℚ ⊗[ℤ] EPic G)
    (hc : (∑ e, honey (s.action e) (L e)) = EPic.pullQ (downMap F) c) :
    EPicR.Shade (RealCoeff.ratIn c) (⋂ e, {z | (q e).sig z = (q e).sig x}) := by
  apply shade_down F s.tall (RealCoeff.rational_ratIn c)
  rw [show EPicR.pull _ _ = RealCoeff.ratIn (EPic.pullQ (downMap F) c) from
    (RealCoeff.ratIn_baseChange _ _).symm, ← hc, map_sum, Set.preimage_iInter]
  exact EPicR.Shade.sum (fun e => (q e).principal hx)

end Sap

lemma pull_price :
    EPicR.pull F (t.price hl) =
    RealCoeff.ratIn (EPic.pullQ (F.trans (S.forgetMap hl)) t.tag) := by
  rw [Stem.price, ← EPicR.pull_comp]
  exact (RealCoeff.ratIn_baseChange _ _).symm

lemma bud_shade (d : Bud hl F t) [PerfectLocal R.p (canopy f)]
    (q : ∀ e, d.Scent (d.std e)) {x : X.Pt} (hx : G.PrincipalPoint x) :
    EPicR.Shade (EPicR.pull F (t.price hl)) (⋂ e, {z | (q e).sig z = (q e).sig x}) := by
  rw [pull_price]
  exact Sap.perfume q hx _ (by rw [Sap.honey_total,d.bill,EPic.pullQ_comp])

variable [PerfectLocal R.p (S.atlas l)] [PerfectLocal R.p (S.gd l).arr]
  [PerfectLocal R.p (S.atlas ⊤)] [PerfectLocal R.p (S.gd ⊤).arr]
  [Pollen R] [RelPicAPI R.p R.k]

lemma pays (ht : t.Flowers hl) : t.Pays hl := by
  intro X G _ _ x hx f F e n Q hr p hp
  obtain ⟨d⟩ := ht F
  obtain ⟨L,hL,cost⟩ := Socket.coat_collection (downMap F) (d.ink e) hr p hp
  let q (i) := Classical.choice (d.scent (hL i))
  refine ⟨⋂ i, {z | (q i).sig z = (q i).sig x}, Set.mem_iInter.mpr (fun i => rfl), ?_⟩
  rw [pull_price, show EPicR.cls _ = RealCoeff.ratIn ((1:ℚ) ⊗ₜ[ℤ] (Q.det hr).cls) by
    rw [RealCoeff.ratIn_tmul,one_smul]; rfl, ← map_add]
  refine Sap.perfume q hx _ ?_
  rw [map_add, ← EPic.pullQ_comp, ← d.bill, ← cost, ← d.toSap.honey_total, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    Pollen.diff (d.margin (d.coat i)) d.large (hL i).near.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
