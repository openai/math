module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade.FacadeTile
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Bill.Valid.BillPayout
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.FareUtil

/-! Centered horizontal panels with discrepancy bound. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade
open DG Lab Supply PIT _root_.CategoryTheory _root_.Filter Topology

variable {r : Wall.Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {o : v.Bids} {M : Metal}
  {W : Stall v o M} {K : Key} {sat : ℚ}


namespace Both

variable {t : Duo x y v} {h : t.Links o}
    {q : Award x y} {D d : ℕ} {μ : ℝ} {budget : Budget} {δ : ℝ}
    {p : Invoice x.P.dir} {j : Invoice y.P.dir} (b : Both h sat W q D d μ budget δ p j)


def west : x.P.desk.Hom v.m.Q.desk :=
  b.ceremony.good.left.good.deskHom b.ceremony.good.mount.healthy

def east : y.P.desk.Hom v.m.Q.desk :=
  b.ceremony.good.right.good.deskHom b.ceremony.good.mount.healthy

def tile : Tile W q.K where
  A := v.m.compass x.H y.H sat
  post
  | .X => p.posted b.west W.reg
  | .Y => j.posted b.east W.reg

lemma mirrors : b.tile.Mirrors sat x y where
  good := by rw [b.key]; exact b.good
  ap := rfl
  fee := rfl
  pair := by rw [b.ready.overhead]; exact Mount.pair b.ceremony.good sat
  aligned := by
    simpa only [hand,Mount.arm,Wall.Counter.H_hor,Mount.inlet_qr]
      using b.ceremony.good.aligned

lemma west_post : b.tile.Prints .X x p b.west := ⟨b.left.eligible,rfl⟩
lemma east_post : b.tile.Prints .Y y j b.east := ⟨b.right.eligible,rfl⟩


open MvPolynomial in
lemma at_west (X) (u) :
    ‖eval (rc u) (b.tile.post .X X) - eval (rc u) (b.tile.post .Y X)‖ ≤
      q.η * (W.P.fare (Complex.I • hor v x - rc u) X).m := by
  rcases b.ceremony.balanced with ⟨rfl,rfl⟩|⟨_,_,_,e,l,r,w⟩
  · rw [b.west_post.post,b.east_post.post,Invoice.posted_empty,Invoice.posted_empty,
      sub_self,norm_zero]
    exact mul_nonneg b.ready.nonneg (b.good.valid.bench.fare_basic
      (Azimuth.price_mem b.mirrors.pair.left _ (by simp)) X).nonneg
  · have z := e.discrepancy b.good.valid b.good.counts l r b.ceremony.nonneg w X (-u)
    rw [map_neg,neg_neg,add_comm,← sub_eq_add_neg] at z
    rw [b.margin]
    exact z

lemma right_panel : b.tile.fan.Right q.η where
  ok := b.ready.ok
  rat := by
    change ∃ r : ℚ, (r:ℝ) = q.K.C
    exact ⟨2*t.C, by rw [b.ready.overhead]; push_cast; rfl⟩
  nonneg := b.ready.nonneg
  safe := b.mirrors.pair.safe
  finite := inferInstance
  bench := b.mirrors.good.valid.bench
  degree s X := by
    cases s
    · exact b.mirrors.degree b.west_post X
    · exact b.mirrors.flip.degree b.east_post X
  balance X a c _ _ := by
    change ‖ev (b.tile.A.pull _) a c - ev (b.tile.A.pull _) a c‖ ≤
      q.η * (W.P.fare (b.tile.A.path (Chevron.point q.K a c Complex.I)) X).m
    rw [b.tile.A.ev_pull,b.tile.A.ev_pull,
      b.mirrors.fare a c (by simp) (u := b.tile.A.locus a c) ⟨0,by simp⟩]
    exact b.at_west X _

end Both
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade
