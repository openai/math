module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.WeightAtlas.Gauge
public import OAI.NumberTheory.Langlands.Grove
import OAI.NumberTheory.Langlands.AG.Cup.Factor

/-! Independence of orchard for the rate formula, using descent to the raw image closure. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

open Langlands

open Langlands.AG Space _root_.CategoryTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {S : Shape R} {O : Layer S} {D : Setting R} [NeZero O.level]
  {X Y : Space R.k} {f : X ⟶ O.sp} {r : Reading D O} {ν : D.Trace}

def WeightAtlas.Glues (M : r.WeightAtlas ν) : Prop :=
  ∀ {X Y : Space R.k} {f : X ⟶ O.sp} {g : Y ⟶ S.atlas O.level} {a : X ⟶ Y},
    IsPullback f a O.spBase g →
    PerfectQP Y → ∀ {n}, DimLE Y n → ∀ (L : ℝ →ₗ[ℚ] ℚ) (z : ECy X n),
      ∃ w, M.Gauges L f g a z w

structure Priced (r : Reading D O) (ν : D.Trace)
    (μ : Cup.Degree O.spAct.gd (S.overhead O.level)) : Prop where
  eqn {X : Space R.k} {f : X ⟶ O.sp} (hx : Cup.Thin O.spAct.gd (S.overhead O.level) f)
    {ι : Type} [Fintype ι] {b : ι → Badge S (baseAlg R.k)}
    (h : Orchard.Cover b (f ≫ O.spBase)) (z) :
    μ.mass f z = ∑ i, ν (r.wingSample (b i) f z) / R.Haar.real (b i).stabilizer

variable [ChartDimAPI R.k] [Steam R.k] [RiseAPI R]
  [S.BedAPI] (ho : O.Valid)

include ho

omit [Good (pt R.k)] [Orientation R.k] in
lemma lifted_thin {g : Y ⟶ S.atlas O.level} {a : X ⟶ Y}
    (s : IsPullback f a O.spBase g)
    (hy : Cup.Thin (S.gd O.level) (S.overhead O.level) g) :
    Cup.Thin O.spAct.gd (S.overhead O.level) f := by
  have hx := ho.bed.charted.pullback hy.charted (S.bed _).charted s
  exact ⟨hx,Steam.dim hy.charted hx
      (Steam.base (S.bed _).charted ho.bed.charted ho.stem hy.charted s) hy.dim,
    ChartedAPI.closed_base hy.closed s.flip,
    by rw [s.range_ptMap]; exact hy.stable.preimage O.spBaseMap⟩

variable [S.Canvas] {M : r.WeightAtlas ν}

private lemma uncharged (d : M.Dispersion) (hg : M.Glues)
    (hx : Cup.Thin O.spAct.gd (S.overhead O.level) f) (z : ECy X (S.overhead O.level)) :
    ∃ p : ℝ, ∀ {ι : Type} [Fintype ι] {b : ι → Badge S (baseAlg R.k)},
      Orchard.Cover b (f ≫ O.spBase) →
      ∑ i, ν (r.wingSample (b i) f z) / R.Haar.real (b i).stabilizer = p := by
  have st := Shape.Stand.screen ho hx
  let g := ((S.atlas O.level).red (closure (Set.range (ptMap (f ≫ O.spBase))))).ι
  have t := st.closure_thin
  have s := pb.isPullback O.spBase g
  have t' := lifted_thin ho s t
  obtain ⟨a,e⟩ : ∃ a, a ≫ g = f ≫ O.spBase :=
    hx.charted.reduced.exists_red_lift _ subset_closure
  let i := s.lift f a e.symm
  have fi : i ≫ pb.fst O.spBase g = f := s.lift_fst ..
  have hp := Cup.proper_of_factor (.of_closedImm hx.charted ho.bed.charted hx.closed)
    (ChartDimAPI.mono (ChartDimAPI.closed_immersion t'.closed)) fi
  have qp := (PQPProper.of_closedImm t.charted (S.bed _).charted t.closed).rep.domain
    (Shape.Canvas.pqp _)
  choose w hw using fun j => hg s qp t.dim (d.l j) (ECy.push i z)
  refine ⟨_,fun {_} _ {b} c => Eq.trans ?_ (d.price ho t' t hw
    (b := b) ⟨c.toOrchard,by rw [range_red]; exact c.close⟩)⟩
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sample_push _ _ (Shape.Stand.screen ho t').whir hp
    (by rw [fi]; exact st.whir),fi]

variable [S.CanopyAPI]

lemma exists_priced (d : M.Dispersion) (hg : M.Glues) : ∃ μ, Priced r ν μ := by
  have aux (X : Space R.k) (f : X ⟶ O.sp) :
      ∃ m : ECy X (S.overhead O.level) →ₗ[ℚ] ℝ,
        Cup.Thin O.spAct.gd (S.overhead O.level) f →
        ∀ {ι : Type} [Fintype ι] {b : ι → Badge S (baseAlg R.k)},
          Orchard.Cover b (f ≫ O.spBase) → ∀ z,
          m z = ∑ i, ν (r.wingSample (b i) f z) / R.Haar.real (b i).stabilizer := by
    by_cases hx : Cup.Thin O.spAct.gd (S.overhead O.level) f
    · have st := Shape.Stand.screen ho hx
      obtain ⟨_,b,c⟩ := st.cover
      refine ⟨∑ i, (R.Haar.real (b i).stabilizer)⁻¹ •
        (ν.restrictScalars ℚ).comp (r.sampleLin (b i) st.whir),?_⟩
      intro _ _ _ _ h z
      obtain ⟨_,e⟩ := uncharged ho d hg hx z
      rw [e h, ← e c,LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_inv_mul]
      rfl
    · exact ⟨0,fun h => False.elim (hx h)⟩
  choose m hm using aux
  exact ⟨⟨fun f => m _ f⟩, ⟨fun hx _ _ _ c z => hm _ _ hx c z⟩⟩

variable {μ : Cup.Degree O.spAct.gd (S.overhead O.level)} (h : Priced r ν μ)

include h

omit [Steam R.k] in
lemma Priced.push
    (hx : Cup.Thin O.spAct.gd (S.overhead O.level) f)
    (g : Y ⟶ X) (hg : ClosedImm g)
    (hy : Cup.Thin O.spAct.gd (S.overhead O.level) (g ≫ f)) (z) :
    μ.mass f (ECy.push g z) = μ.mass (g ≫ f) z := by
  have st := Shape.Stand.screen ho hx
  obtain ⟨_,b,c⟩ := st.cover
  rw [h.eqn hx c,h.eqn hy (b := b) (by rw [Category.assoc]; exact c.pre g)]
  simp only [sample_push _ _ st.whir (.of_closedImm hy.charted hx.charted hg)
    (Shape.Stand.screen ho hy).whir]

lemma Priced.nonneg [ECyAPI R.k] (hν : D.Balanced ν)
    (hx : Cup.Thin O.spAct.gd (S.overhead O.level) f)
    {z : ECy X (S.overhead O.level)} (hz : z.Effective) :
    0 ≤ μ.mass f z := by
  obtain ⟨_,_,c⟩ := (Shape.Stand.screen ho hx).cover
  rw [h.eqn hx c]
  exact Finset.sum_nonneg fun _ _ => sample_nonneg ho hx r _ hν hz

lemma Priced.average (d : M.Dispersion)
    {g : Y ⟶ S.atlas O.level} {a : X ⟶ Y}
    (s : IsPullback f a O.spBase g)
    (hy : Cup.Thin (S.gd O.level) (S.overhead O.level) g)
    {z} {w : d.I → ECy Y (S.overhead O.level)} (hw : ∀ j, M.Gauges (d.l j) f g a z (w j)) :
    μ.mass f z = ∑ j, d.c j * (S.rawDegree O.level).mass g (w j) := by
  obtain ⟨_,b,c⟩ := (Shape.Stand.raw hy).cover
  have hx := lifted_thin ho s hy
  rw [h.eqn hx (b := b) (by rw [s.w]; exact c.pre a)]
  exact d.price ho hx hy hw c

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
