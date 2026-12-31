module

public import OAI.NumberTheory.Langlands.Glue
public import OAI.NumberTheory.Langlands.AG.ECy.Cap

/-! Construction and compatibility with cutting. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.WeightAtlas

open AG Space _root_.CategoryTheory

class Sheer (k : Type) [Field k] : Prop where
  cancel {X Y Z : Space k} (hx : Charted X) (hy : Charted Y) (hz : Charted Z)
    {a : X ⟶ Y} {b : Y ⟶ Z} (m : MiniEtale b) :
    MiniEtale (a ≫ b) → MiniEtale a
  echo {X Y : Space k} (hx : Charted X) (hy : Charted Y)
    {a : X ⟶ Y} (m : MiniEtale a) : Echo a

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}
  {r : Reading D O} {ν : D.Trace} {X Y X' Y' : Space R.k}
  {f : X ⟶ O.sp} {g : Y ⟶ S.atlas O.level} {a : X ⟶ Y}
  [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k] [ChartDimAPI R.k] [ECyAPI R.k]
  [S.BedAPI] [Steam R.k] [RiseAPI R] [NeZero O.level]

lemma glues [Sheer R.k] [WeightAtlasAPI R] (ho : O.Valid)
    (M : r.WeightAtlas ν) : M.Glues := by
  intro X Y f g a s hy n hd L z
  have hc := (S.bed O.level).charted
  have hx := ho.bed.charted.pullback hy.charted hc s
  have ma := Steam.base hc ho.bed.charted ho.stem hy.charted s
  have low := pb.isPullback M.q g
  let l := pb.fst M.q g
  let u := pb.snd M.q g
  have hv := M.chart.charted.pullback hy.charted hc low
  have high (i) : ∃ t, IsPullback l t (M.σ i) f ∧ t ≫ a = u ∧ MiniEtale t := by
    have e : (l ≫ M.σ i) ≫ O.spBase = u ≫ g := by rw [Category.assoc,M.over]; exact low.w
    let t := s.lift _ _ e
    have h : t ≫ a = u := s.lift_snd ..
    refine ⟨t,?_,h,Sheer.cancel hv hx hy.charted ma ?_⟩
    · refine IsPullback.of_bot ?_ (s.lift_fst _ _ e).symm s
      rw [M.over,h]
      exact low
    · rw [h]
      exact .of_etale (ChartedAPI.etale_base M.chart.etale low)
  choose t hh ht hm using high
  exact Wheel.ascend ⟨s,_,_,_,low,t,hh,ht,hm⟩ hy hc
    (Sheer.echo hx hy.charted ma) hd L z

omit [Steam R.k] in
lemma Gauges.cap {M : r.WeightAtlas ν} {L : ℝ →ₗ[ℚ] ℚ}
    (ho : O.Valid)
    {j : Y' ⟶ Y} {k : X' ⟶ X} {a' : X' ⟶ Y'}
    (t : IsPullback a' k j a)
    (hy : PerfectQP Y) (hy' : PerfectQP Y')
    {n m} (hd : DimLE Y' m) (dx : DimLE X' m)
    {z : ECy X n} {w} (h : M.Gauges L f g a z w)
    {α : Op j} (ha : α.HasDegree (n-m)) :
    M.Gauges L (k ≫ f) (j ≫ g) a' (ECy.cap (α.base t) m z) (ECy.cap α m w) := by
  obtain ⟨whe,e⟩ := h
  have s := whe.base
  have s' := t.flip.paste_horiz s
  have hc := (S.bed O.level).charted
  have hx := ho.bed.charted.pullback hy.charted hc s
  have hx' := ho.bed.charted.pullback hy'.charted hc s'
  have hv := M.chart.base (hy.rep hc _) whe.low.flip
  have hj := hy'.rep hy.charted j
  have low := pb.isPullback j whe.u
  let u' := pb.fst j whe.u
  let p := pb.snd j whe.u
  have hv' := hv.base hj low
  have high (i) : ∃ b, IsPullback b p k (whe.t i) ∧ b ≫ a' = u' := by
    have c : u' ≫ j = (p ≫ whe.t i) ≫ a := by rw [Category.assoc,whe.over]; exact low.w
    refine ⟨_, IsPullback.of_right ?_ (t.lift_snd _ _ c) t,t.lift_fst ..⟩
    rw [t.lift_fst,whe.over]
    exact low
  choose b hhigh eb using high
  have et i := (whe.etale i).etale hv.domain
  refine ⟨⟨s',_,_,u',low.flip.paste_horiz whe.low,b,
    fun i => (hhigh i).flip.paste_horiz (whe.high i),
    eb,fun i => MiniEtale.of_etale (ChartedAPI.etale_base (et i) (hhigh i).flip)⟩,?_⟩
  change ECy.pull (pb.fst _ _) _ = ∑ i, _ • ECy.pull (b i) _
  rw [ECy.pull_cap hy.charted hy'.charted hv.charted hv'.charted hj hd ha hv.etale low,e,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,ECy.pull_cap hx hx' hv.charted hv'.charted (hj.base t) dx (ha.base t)
    (et i) (hhigh i),Op.base_base]
  have e' : α.base ((hhigh i).paste_horiz t) = α.base low :=
    Op.base_congr _ (eb i) (whe.over i)
  rw [e']

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.WeightAtlas
