module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.OnSale
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Outlet

/-!
# The post geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross

open ED ED.Torsion ED.Code
open Mirror Spindle
open scoped Ac Space Matrix

open Down

variable {G : Ac.{0}} [Abel G] [Space G] {X : G} {n : Type} [Fintype n]
    [Division] [TorsionData] [Phases]
variable {I J : Type} [Fintype I] [Fintype J]
variable {R : Type} {S : Atelier G R} {b : Bundle n X}

namespace Station

variable (s : Station b I J)

omit [Fintype n] [Division] [TorsionData] [Phases] in
lemma neg_pull (W : Width (Fin 2)) (L : Rows n) :
    (-W).pull L = - (W.pull L) := by
  simpa using Width.smul_pull (-1:ℚ) W L

lemma costP (j) :
    (s.cost.U j).pull (mp s.L) = -(s.left j).width := by
  simp [cost,rates,left,pos,Batch.left,Stripe.width,neg_pull,Width.smul_pull,Width.sq_pull]

lemma costJ (k) :
    (s.cost.V k).pull (mp s.L) = -(s.right k).width := by
  simp [cost,rates,right,neg,Stripe.width,neg_pull,Width.smul_pull,Width.sq_pull,
    Batch.right_row,Batch.right_d]

lemma countP (j) : Fintype.card (s.left j).Coord = s.cost.m j := by
  unfold Stripe.Coord
  rw [Fintype.card_prod,Fintype.card_fin]
  rfl

lemma countJ (k) : Fintype.card (s.right k).Coord = s.cost.n k := by
  unfold Stripe.Coord
  rw [Fintype.card_prod,Fintype.card_fin]
  rfl

variable (T : S.Table s.A) {x : S.M X} (he : S.Iso S.tr x (T.m 0) s.gear.e)
  (hv : ∀ a, S.Sound x x (b.V a))

include he hv

lemma late [Measured G] [TorsionLaws] [UnaryLaws] [PhaseLaws] :
    LocalPost (outlet T (fun W => W.pull (mp s.L)) x (Col.num (I × J)))
      s.cost s.P s.Jcut s.edge := by
  let y := S.col (Col.num (I × J)) x
  let source (r : Stripe I n) := stack T (-r.width) r.Coord
  let sink (r : Stripe I n) := stack T r.width r.Coord
  have gauge (r) : S.Iso S.tr _ y (s.gauge r) := s.gear.strict T he hv _
  have hi (j) : S.Sub S.tr (source (s.left j)) y (s.liftP j) := by
    have paid := s.gear.stars.paid (s.entersP j).panel (s.entersP j).stripe
    exact (paidSub T paid.1).seq (gauge _).sub
  have hp (k) : S.Qu S.tr y (sink (s.test k)) (s.downJ k) := by
    have hg : (s.test k).Good (s.neg k).panel := (s.ok.neg k).test_good ..
    exact (gauge _).symm.qu.seq (paidQu T (s.gear.stars.paid (s.entersJ k).panel hg).2)
  have edge j k (e : Reactor.Edge j k) :=
    tiles (hi j) (hp k) (paidQu T (s.spokes.paidPos j))
      (paidSub T (s.spokes.paidNeg k)) (s.connect e)
  constructor
  · intro j
    rw [← s.rangeP]
    exact stack_sell T (tileRange (hi j)) (s.costP j) (s.countP j)
  · intro k
    rw [← s.rangeJ]
    have paid := s.gear.stars.paid (s.entersJ k).panel (s.entersJ k).stripe
    exact stack_sell T (tileRange ((paidSub T paid.1).seq (gauge _).sub))
      (s.costJ k) (s.countJ k)
  · intro j k e
    rw [← s.rangeP, ← s.kerJ]
    exact stack_sell T (edge j k e).1 rfl (Fintype.card_fin _)
  · intro j k e
    rw [← s.rangeP, ← s.kerJ]
    exact stack_sell T (edge j k e).2 rfl (Fintype.card_fin _)

end Station

lemma Gear.post [Measured G] [TorsionLaws] [UnaryLaws] [PhaseLaws]
    (z : Gear b) (T : S.Table z.A) {x : S.M X}
    (he : S.Iso S.tr x (T.m 0) z.e)
    (hv : ∀ a, S.Sound x x (b.V a))
    {L} (full : Full L) :
    GeoPost L b.T (Space.scalar X) b.scanner
      (outlet T (fun W => W.pull (mp L)) x) := by
  intro I J _ _ c B _ ok
  let s : Station b I J := ⟨z,c,B,_,L,full,rfl,ok⟩
  exact s.late T he hv

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross
