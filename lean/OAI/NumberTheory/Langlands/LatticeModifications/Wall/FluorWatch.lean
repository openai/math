module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Ride
public import OAI.NumberTheory.Langlands.LatticeModifications.Label

/-!
# Postmark sensors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {q : Eon} {r : ℕ}
variable [ReelBase R]
namespace Lug

variable {l : ℕ} (Z : Lug S l) (h : q.Valid S r) (c : S.Center)
variable (k : l ≤ q.l) (a : S.Fits 1 l)

/-- Back to the lug itself. -/
abbrev porch : (Z.node h c.i k Unit).space ⟶ Z.space :=
  Z.twistMap (r := h.reed c.i Unit) k

abbrev porchMap := (Z.twist_equivariant (r := h.reed c.i Unit) k).map

lemma street :
    (Z.view h c.i k Unit).f ≫ h.streetOne c =
    Z.porch h c k ≫ (Z.map ≫ S.run a) := by
  rw [h.street_via c k a, ← Category.assoc, ← Category.assoc]
  congr 1
  exact (Z.twist_pullback (r := h.reed c.i Unit) k).w.symm

lemma street_arr :
    (Z.view h c.i k Unit).map.arr ≫ (h.streetMap c).arr =
    (Z.porchMap h c k).arr ≫ (Z.gdMap.arr ≫ (S.runMap a).arr) := by
  rw [h.street_arr c k a, ← Category.assoc, ← Category.assoc]
  congr 1
  refine hom_ext fun A x => Reframe.Arrow.ext ?_ ?_
  · exact congrArg (fun f => Hom.app f _) (Z.twist_pullback (r := h.reed c.i Unit) k).w.symm
  · exact (Shape.Actor.lower_lower ..).trans (Shape.Actor.lower_lower ..).symm

end Lug

namespace Shape.Center.Latch.Radiant

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
variable {c : S.Center} {T : Trait S} {n : ℕ+} {L : c.Latch T n}
variable (F : L.Radiant) (h : q.Valid S r) (k : L.level ≤ q.l)

include F

lemma qaim (x) : ptMap (h.streetOne c) (ptMap (L.Qview h k).f x) ∈ c.aim := by
  rw [← ptMap_comp, L.cloak.Q.street h c k F.fits, ptMap_comp]
  exact F.focused (Set.mem_range_self _)


variable [TrayAPI R.p R.k R.n R.E]

lemma focus (x) : ptMap ((L.Qview h k).f ≫ h.pipe c.i Unit) x ∈
    (h.height c.i).focal R.p R.k R.σ c.a := by
  rw [ptMap_comp]
  exact (h.roadPose c).focal _ (F.qaim h k x)

variable [PostmarkAPI R.p R.k R.n R.E] [Pristine R.p R.k R.n R.E]

def sensor : L.Sensor h k := by
  let f := (L.Qview h k).f ≫ h.pipe c.i Unit
  let zone (z : Postmark R.p R.k R.n R.σ r) := ptMap f ⁻¹' (h.height c.i).lit c.a z
  have u : ⋃ z, zone z = (L.Qnode h k).cap := by
    have cap : (L.Qnode h k).cap = ptMap f ⁻¹' (h.height c.i).cape R.p R.k R.σ Unit := by
      rw [show ptMap f = _ from funext (ptMap_comp _ _)]
      exact congrArg (ptMap (L.Qview h k).f ⁻¹' ·) (h.tap_cap c.i Unit).symm
    rw [cap]
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_,h⟩ => c.a.chroma_cap _ _ _ h, c.a.chroma_cover _ _ (F.focus h k x)⟩
  have o (z) : IsClopen (zone z) :=
    c.a.patch_clopen _ _ _ f (Set.range_subset_iff.mpr (by
      intro x
      rw [ptMap_comp]
      exact F.focus h k x))
  refine
    { zone := zone
      clopen := o
      stable := fun z => (h.height c.i).lit_stable c.a z
        ((L.Qview h k).map.trans (h.tap c.i Unit)) (Set.range_subset_iff.mpr (F.focus h k))
      union := u
      cap := ⟨(L.Qnode h k).closed, by rw [← u]; exact isOpen_iUnion fun z => (o z).isOpen⟩
      read := ?_ }
  intro z y
  have focus := F.focus h k (point y ⊥)
  rw [ptMap_point, comp_app] at focus
  rw [Set.mem_preimage, ptMap_point, comp_app]
  refine (c.a.chroma_iff _ _ _ (Field.toIsField R.k) _ _ focus).trans ?_
  constructor
  · rintro ⟨d,p,q⟩
    obtain ⟨b,pick,rfl⟩ := (h.tap_picked ..).mp p
    exact ⟨b,pick,q⟩
  · rintro ⟨b,p,q⟩
    exact ⟨_,(h.tap_picked ..).mpr ⟨_,p,rfl⟩,q⟩


lemma hit {X} (t : EO.Profile (L.Qnode h k).gd X)
    (W : h.Ride c (t.post (L.Qview h k).map))
    {z} (u : t.Cut ((F.sensor h k).zone z) Set.univ)
    (x : X.Pt) :
    ptMap W.P.wing x ∈ (h.height c.i).lit c.a z := by
  apply (h.height c.i).lit_rect c.a z _ _ W.sideways
  · apply W.P.focal
    have aimed : ptMap W.P.traffic ⁻¹' c.aim = Set.univ := by
      have e : t.Cut Set.univ Set.univ := rfl
      refine W.upright.cut F.bearing.stable (e.post ((L.Qview h k).map.trans (h.streetMap c)) ?_)
      exact Set.eq_univ_of_forall (fun y => by rw [Set.mem_preimage, ptMap_comp]; exact F.qaim h k y)
    exact Set.eq_univ_iff_forall.mp aimed x
  · exact u.post ((L.Qview h k).map.trans (h.tap c.i Unit)) rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Radiant
