/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Slots
public import OAI.NumberTheory.RankCircuits.Harp.PatternWhirr
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Expand

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Harp.Pattern Harp.Arc ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {A I : NSA.Obj.{0}}
  {X Y : z.Z.Pt} {u v : Line z.E}

lemma Mellow.adjoin {z : Archive} [z.Ukulele] {c : ToneSpace z.E ⟶ᵢ I}
    {X Y} (m : z.Mellow c X) (e : Loss.Expand z.sounds X Y) :
    z.Mellow c Y :=
  fun u b dye => e.fixed _ (z.sounds_comm _ (z.mem_sounds b)) (m u b dye)

def spit (X : z.Z.Pt) (u : Line z.E) := X.feed (z.whirr u) X rfl

@[legal] lemma legal_spit : Legal z.spit := by unfold spit; legal

lemma spit_le :
    z.spit X u ≤ Y ↔ X.Entry (z.whirr u) Y ∧ X ≤ Y :=
  Pt.feed_le _

lemma le_spit : X ≤ z.spit X u := Pt.le_feed _

lemma spit_soft (su : Soft u) :
    z.spit X u ≤ Y ↔ z.Transmits u X Y ∧ X ≤ Y :=
  z.spit_le.trans (and_congr_left' ⟨fun e => ⟨su,e⟩, Transmits.entry⟩)

lemma spit_vivid (a : Vivid u) :
    z.spit X u = z.sound u X ⊔ X := by
  apply eq_of_forall_ge_iff
  intro Y; rw [z.spit_soft a.soft, z.transmits_sound a, sup_le_iff]

lemma spit_add (su : Soft u) (e : z.Transmits v X X) :
    z.spit X (u + v) = z.spit X u := by
  apply eq_of_forall_ge_iff
  intro Y; rw [z.spit_soft (su.add e.soft), z.spit_soft su, and_congr_left_iff]
  intro l; have h := e.mono le_rfl l
  refine ⟨fun k => ?_,fun k => k.add h⟩
  rw [← show u + v + -v = u by standardize; exact add_neg_cancel_right _ _]
  exact k.add h.neg

lemma spit_windfall (X u) :
    (z.spit X u).tr - X.tr = z.noise u X X :=
  Pt.tr_feed _

lemma expand_spit (m : z.Gentle X) (su : Soft u) :
    Loss.Expand z.sounds X (z.spit X u) where
  le := z.le_spit
  keep P move join p := by
    have a : Vivid (u + adjust u) := ⟨su.add (soft_adjust u), slot_safe u 0⟩
    have e : z.Transmits (adjust u) X X :=
      m.transmits (dyed_cast _) (soft_adjust u)
    rw [← z.spit_add su e,z.spit_vivid a]
    apply join _ (Set.insert_nonempty _ _) _ _ isLUB_pair
    rintro _ (rfl|rfl)
    · exact move _ (z.mem_sounds a) _ p
    · exact p

variable [topS.Small A] [Nonempty A] {a : Book z.E A}

/-- The joint image, including X. -/
def burst (X : z.Z.Pt) (a : Book z.E A) := Pt.hull (fun i => z.spit X (a i))

def windfall (X : z.Z.Pt) (a : Book z.E A) := (z.burst X a).tr - X.tr

@[legal] lemma legal_burst : Legal (z.burst (A:=A)) := by unfold burst; legal
@[legal] lemma legal_windfall : Legal (z.windfall (A:=A)) := by unfold windfall; legal

lemma burst_le :
    z.burst X a ≤ Y ↔ ∀ i, z.spit X (a i) ≤ Y :=
  Pt.hull_iff (by legal)

lemma spit_le_burst (i) : z.spit X (a i) ≤ z.burst X a := z.burst_le.mp le_rfl _

lemma le_burst : X ≤ z.burst X a := z.le_spit.trans (z.spit_le_burst (Classical.ofNonempty))

lemma burst_vivid (ha : ∀ i, Vivid (a i)) :
    z.burst X a ≤ Y ↔ (∀ i, z.sound (a i) X ≤ Y) ∧ X ≤ Y := by
  simp [z.burst_le, z.spit_vivid (ha _), sup_le_iff, forall_and]

lemma expand_burst (m : z.Gentle X) (sa : CheapBook a) :
    Loss.Expand z.sounds X (z.burst X a) where
  le := z.le_burst
  keep P move join p := by
    apply join _ (Set.range_nonempty _) _ _ (Pt.hull_spec (by legal))
    rintro _ ⟨i,rfl⟩
    exact (z.expand_spit m (sa i)).keep P move join p

lemma windfall_nonneg (X) (a : Book z.E A) : 0 ≤ z.windfall X a :=
  sub_nonneg.mpr (Pt.tr_mono z.le_burst)

lemma windfall_zero (h : ∀ i, z.Transmits (a i) X X) : z.windfall X a = 0 := by
  have e := z.burst_le.mpr (fun i => (z.spit_soft (h i).soft).mpr ⟨h i,le_rfl⟩)
  unfold windfall; rw [le_antisymm e z.le_burst, sub_self]

end OAI.NumberTheory.RankCircuits.Archive
