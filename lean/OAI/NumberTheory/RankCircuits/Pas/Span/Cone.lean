/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Boiler.Hold
public import OAI.NumberTheory.RankCircuits.VF.ArrivalSignal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096


namespace Pas.Deck
variable {z : Archive} {p : HPrime} {X Y Z : z.main.H.Obj}

/-- Cocone with matching actions. -/
lemma cocone {K : Deck z p X} {L : Deck z p Y} {f : X ⟶ₕ Z} {g : Y ⟶ₕ Z}
    (s : f.Surjective)
    (beam : ∀ A, z.main.OkLocal A →
      ∃ u : Z.End, f.comp (K.spin A) = u.comp f ∧ g.comp (L.spin A) = u.comp g) :
    ∃ M, K.Link M f ∧ L.Link M g := by
  have c : K.Closed f.ker := by
    intro A a
    obtain ⟨_,h,_⟩ := beam A a
    rw [Hom.image_le_iff]
    intro x hx
    rw [Hom.mem_ker,← Hom.comp_apply,h,
      Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]
  refine ⟨_, K.link_down s c, fun A a => ?_⟩
  obtain ⟨_,h,k⟩ := beam A a
  rw [k,right_epi s (h.symm.trans (K.link_down s c a))]

end Pas.Deck

namespace VF.Arrival
variable {z : Archive} {L T H : Slot} {p : HPrime} {k : ℕˢ}
variable (a : Arrival z L T H p k)
include a

lemma lowLand (hp : InPacket p) : Landing z L p .canon := hp.landing a.pair.low
lemma highLand (hp : InPacket p) : Landing z H p .canon := hp.landing a.live


lemma lowEpi : (z.main.lo L T p).Surjective := z.main.lo_surj a.pair
lemma highEpi : (z.main.hiOn L T H p).Surjective :=
  z.main.hiOn_surj a.pair a.live a.sub.le

lemma lowPush (A) :
    a.lowEpi.push (z.main.dyHome L p .canon A) = a.lo.map A := by
  ext1
  rw [Hom.Surjective.cut_push,z.main.cut_dyHome _ a.pair.has,
    CutMap.cut_map,a.lo_apply]

lemma highPush (A) :
    a.highEpi.push (z.main.dyHome H p .canon A) = a.hi.map A := by
  ext1
  rw [Hom.Surjective.cut_push,z.main.cut_dyHome _ a.pair.has,
    CutMap.cut_map,a.hi_apply]

lemma cone [PlaceAPI] (hp : InPacket p) :
    ∃ M, (a.lowLand hp).deck.Link M (z.main.lo L T p) ∧
      ((a.highLand hp).deck.retag k).Link M (z.main.hiOn L T H p) := by
  apply Deck.cocone a.lowEpi
  intro A u
  have t := test_still (hp.test z)
  have r := z.main.beam_commOn a.pair a.pair.low le_rfl a.live a.sub.le u
    (u.retag k) (t.coherent _) (t.coherent _) (by
      intro v σ; rw [← z.main.retag_asHigh,← z.main.retag_add_tag, neg_add_cancel, z.main.retag_zero_tag])

  rw [a.pair.loOn_self] at r
  exact ⟨_,r.1.symm,r.2.symm⟩
