module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Plumbing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hose
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlumb
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage
import OAI.NumberTheory.Langlands.AG.ValuativeCriterion
import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-! # Using properness above a layer -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {G : Ground}

lemma frac_generic {A : G.Alg} [IsDomain A] {x : G.line A}
    (h : core.proj G.p A x ≠ 0) (p) :
    point (G.line.map (toFrac A) x) p ∈ G.generic := by
  rw [G.generic_eq, show p = ⊥ from Subsingleton.elim ..]
  intro he
  have hv : core.proj _ _ (G.line.map (toFrac A) x) = 0 :=
    (G.coordinate.zeroSet_field (K := FractionRing A) _).mp he
  exact h (IsFractionRing.injective A (FractionRing A) (by
    rw [map_zero]
    exact (ConcreteCategory.congr_hom (core.map_proj G.p (toFrac A)) x).symm.trans hv))

public lemma awning [ChartedAPI G.k] {X Y : Space G.k} {f : X ⟶ Y} {t : Y ⟶ G.line}
    (hy : Charted Y) (hf : PQPProper f) (hi : IsoAbove f (ptMap t ⁻¹' G.generic))
    {A : G.Alg} (hv : VClosed A) (y : Y A) (ht : core.proj G.p A (t.app y) ≠ 0) :
    ∃! x, f.app x = y := by
  have := hv.domain
  have := hv.valuation
  obtain ⟨x,hx,ux⟩ := hi (Y.map (toFrac A) y) (by
    intro p
    rw [Set.mem_preimage,ptMap_point,t.naturality]
    exact frac_generic ht p)
  obtain ⟨B,j,hj,b,rfl⟩ := hose_chart hy hv y
  let z : pb f j (fracAlg A) :=
    ⟨(x,b ≫ toFrac A),hx.trans (j.naturality (toFrac A) b).symm⟩
  have hp := hf.base (pb.isPullback f j)

  have := (hp.rep.domain hj.domain).qcSepScheme
  obtain ⟨w,eq,e⟩ := hp.universallyClosed.valuativeExistence (representable _) z b rfl
  have hw : f.app w.1.1 = j.app b := w.2.trans (congrArg j.app e)
  refine ⟨_,hw,fun v ev => hf.separated.valuativeUniqueness v _ ?_ (ev.trans hw.symm)⟩
  exact (ux _ ((f.naturality _ _).trans (congrArg _ ev))).trans (congrArg (·.val.1) eq.symm)

namespace Deck

variable {R : Roster} [ChartedAPI R.k] {S : Shape R} {O : Layer S} {σ : Type}

public lemma Valid.opens {Y : Deck O σ} (hy : Y.Valid) (hm : PerfectQP (R.meadow σ))
    {A : R.Alg} (hv : VClosed A) (x : O.space A) (z : R.meadow σ A)
    (ht : core.proj R.p A (O.t.app x) ≠ 0) :
    ∃! y, Y.project.app y = (x,z) :=
  awning (t := prod.fst ≫ O.t) (hy.layer.charted.prod hm.charted)
    hy.proper hy.iso hv _ ht

public lemma play (R : Roster) [ChartedAPI R.k]
    (hm : ∀ (ι : Type) [Finite ι], PerfectQP (R.meadow ι)) : PlayAPI R where
  unique := by
    intro S O σ _ Y hy D F r t ht d p w
    obtain ⟨x,hx,ux⟩ := r.finds hy.layer ht p d
    have hb := R.proj_bij F.ring
    choose z hz using fun i => hb.2 (w i)
    obtain ⟨y,he,uy⟩ := hy.opens (hm σ) F.ball_vClosed x z (by
      rw [hx.param]
      change t ≠ 0
      rintro rfl; simp at ht)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    refine ⟨y, ⟨hx,hz⟩, ?_⟩
    rintro v ⟨hv,e⟩
    exact uy v (Prod.ext (ux _ hv) (funext fun i => hb.1 ((e i).trans (hz i).symm)))

end Deck
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
