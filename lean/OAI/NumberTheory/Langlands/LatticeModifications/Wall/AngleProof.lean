module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DeformDegree
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RiserFiber

/-! Derivation of the wing orientation API. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Shape

variable (R : Roster)

private lemma toZero {X : Space R.k} {ι : Type} {z : X (baseAlg R.k)}
    {f : X ⟶ R.meadow ι} (h : f.app z = fun _ => 0) :
    ((ptIso R.k).hom ≫ ofPoint z) ≫ f = R.meadowOrigin _ := by
  refine hom_ext fun A _ => ?_
  change f.app (X.map (fromBase A) z) = fun _ => 0
  rw [Hom.naturality,h]
  exact funext fun _ => map_zero _

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Ground.Basis R.toGround] [FlatAPI R.k] [Good (pt R.k)] [OpenSurjAPI R.k]
  [ChowPointAPI R.k] [LocalDegreeAPI R.k]

variable {R} {S : Shape R} (l k : ℕ) [NeZero l] (x : S.FullMat (baseAlg R.k))

private lemma span_result [NeZero k] :
    IsolatedAt (spanWing k x) (S.loftOrigin l) ∧
      localDegree (spanWing k x) (S.loftOrigin l)
        ((S.loftOp l).eval (ptClass _))
        ((R.meadowOp _).eval (ptClass _)) = 1 :=
  Ground.unit_degree (toZero _ rfl) (toZero _ (spanWing_zero k x))
    loft_open.2 (fun _ _ _ _ v => span_order k ValuationRing.dvd_total x v)

private lemma glide_result :
    IsolatedAt (glide l k x l) (S.platformOrigin l) ∧
      localDegree (glide l k x l) (S.platformOrigin l)
        ((S.platformOp l).eval (ptClass _))
        ((S.atlasOp l).eval (ptClass _)) = 1 := by
  obtain ⟨hi,hm⟩ := Ground.unit_degree (x := S.platformOrigin l)
    (toZero _ pins_zero) (toZero _ (spanGlide_zero k x)) pins_open
    (fun _ _ _ _ z => glide_order k ValuationRing.dvd_total x z)
  unfold spanGlide at hi hm
  have hg := hi.of_comp
  refine ⟨hg,?_⟩
  have hx := reeds_open (jet l x)
  rw [S.reeds_orientation (jet l x)]
  have := R.meadow_good (S.Full l)
  have := R.chart_good hx
  have := R.chart_good (show OpenImm (S.pins l) from pins_open)
  have hd := (pt_duality _).strong (R.chart_strong hx)
  have he := (pt_duality _).strong (R.meadow_strong (S.Full l))
  rw [localDegree_comp hg (hx.isolatedAt _) _ hd he] at hm
  have one (z : pt R.k ⟶ S.atlas l) :
      localDegree (reeds (jet l x)) z
        ((R.chartOp _ (reeds (jet l x))).eval (ptClass _))
        ((R.meadowOp _).eval (ptClass _)) = 1 := by
    rw [Ground.chartOp, Op.thenAs_eval _ _ _ (.of_good _)]
    exact localDegree_open hx z he
  rwa [one,mul_one] at hm

variable (R)

theorem angleLaw : AngleLaw R where
  meadow := ⟨fun ι _ => R.meadow_strong ι⟩
  isolation := { span := fun _ _ _ _ x => (span_result _ _ x).1
                 glide := fun _ _ _ x => (glide_result _ _ x).1 }
  atlas _ _ _ := R.chart_strong reed_open.2
  loft _ _ _ := R.chart_strong loft_open.2
  platform _ _ _ := R.chart_strong pins_open
  reeds := reeds_orientation _
  wing_degree _ _ _ _ x := (span_result _ _ x).2
  glide_degree _ _ _ x := (glide_result _ _ x).2

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
