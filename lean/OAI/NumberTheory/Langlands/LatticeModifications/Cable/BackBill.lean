module

public import OAI.NumberTheory.Langlands.LatticeModifications.Paying
import OAI.NumberTheory.Langlands.LatticeModifications.RelPicFr

/-! # Rotation cost by Frobenius on relative determinant -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cable

open AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]

private lemma same {X : Space k} {G : GD X} {n : ℕ} {s t : GhostSystem p G n}
    {L M : s.Lat} {L' M' : t.Lat}
    (h : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (g : G.arr A), s.mat g = t.mat g)
    (hL : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), L.atPt x = L'.atPt x)
    (hM : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), M.atPt x = M'.atPt x) :
    L.relPic M = L'.relPic M' := by
  have : s = t := by
    cases s; cases t; congr
    funext A _ g
    exact h g
  subst t
  rw [GhostSystem.Lat.ext @hL, GhostSystem.Lat.ext @hM]

public theorem backAPI [RelPicAPI p k] : BackAPI p k where
  post := by
    intro _ X G _ _ n E a b v i hv σ D e
    rw [Pass.post, Pass.post, ← zpow_natCast, ← zpow_neg, ← (hv.near _).relPic_fr]
    refine same (fun _ => Gauge.im_back ..) ?_ fun _ => (Lat.map_std _).symm
    intro A _ x
    dsimp only [GhostSystem.Lat.fr]
    rw [Pass.rel_at, Pass.rel_at, Lat.map_ofFrame]
    exact congrArg _ (Gauge.im_back ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Cable
