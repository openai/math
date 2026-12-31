module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.Ash
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.Crowd
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BroadRam

/-! # Proof of stage fuel criterion -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke

open _root_.CategoryTheory AG Space GD
variable {R : Roster} {S : Shape R} {D : Setting R}
variable {A : Ordnance S}
open Filter Ordnance

variable {X : A.Rig} {J : EPicR X.farm.special.gd} {x : X.farm.special.space.Pt}

lemma ash [ScreenAPI R] [ChartedAPI R.k] [CourtyardAPI R.k] [PDAPI R.k]
    {P : Layer S} {r : Reading D P} {Z : Special P}
    (v : P.Valid) {N : EPicR Z.gd} (k : Test r N) :
    Approx {L | Glows (spool r Z) L} N :=
  k.mono fun _ => glows v

lemma sector_closure [LandAPI S] : sector X x ⊆ closure {x} := by
  have i : ClosedImm X.farm.spIncl :=
    X.nice.layer.habit.closed.base (pb.isPullback ..).flip
  intro _ h
  exact specializes_iff_mem_closure.mp (i.pt.isInducing.specializes_iff.mp h)


lemma strict [ScanAPI R] [ChartDimAPI R.k] [ShelterAPI S]
    (min : IsMin x) (s : Strict X J x) : Beacon X J x := by
  obtain ⟨P,r,_,Y,a,Yv,reads,t⟩ := s
  have v := valid_special (ScanAPI.sp Yv.layer).chart Yv
  refine ⟨P,r,a.layer,Yv.layer,reads,fun q e => ?_⟩
  have sur := tour a X.nice.toValid Yv
    (((a.layer.broad_ram Yv.layer X.nice.layer).base (pb.isPullback ..).flip).isOpenMap)
  obtain ⟨p,rfl⟩ := sur q
  erw [← ptMap_comp (enter a.special).map, enter_proj] at e
  have := v.charted.quasiSober
  obtain ⟨y,h,sp⟩ := row p
  have l : ptMap a.special.map y ≤ x :=
    (sp.map (continuous_ptMap a.special.map)).trans (.of_eq e)
  let shel := v.shelters_component h
  let b := shel.map.trans a.special
  let c : Special.Map a.layer shel.piece X.farm.special :=
    ⟨_,b.over,b.equivariant⟩
  have vv := shel.valid v isClosed_closure
  refine ⟨shel.piece,c,vv,?_,?_⟩
  · obtain ⟨u,eu⟩ := (range_red _).symm.subset (specializes_iff_mem_closure.mp sp)
    refine ⟨u,?_⟩
    rw [← eu, ← ptMap_comp]
    rfl
  · erw [collect_congr c b rfl, collect_trans shel.map a.special J]
    have : T0Space X.M.special.space.Pt := (valid X).charted.t0
    exact t _ h (le_antisymm l (min l)) _ vv

structure Pass {P : Layer S} (r : Reading A.D P) (f : P.Map X.O)
    (J : EPicR X.farm.special.gd) where
  Z : Special P
  valid : Z.Valid
  a : Special.Map f Z X.farm.special
  test : Test r (collect a J)

variable [ScreenAPI R] [ScanAPI R] [ChartDimAPI R.k] [CourtyardAPI R.k] [PDAPI R.k]

lemma sound [LandAPI S] (g : A.Armed) (body : A.Body)
    (w : Beacon X J x) : X.Smolders (sector X x) J := by
  obtain ⟨P,r,f,v,reads,t⟩ := w
  let E := venue f X.farm.special
  let u := proj f X.farm.special
  have vx := valid X
  have pc := (ScanAPI.sp v).chart
  have ev : E.Valid := valid_venue f v pc (ScanAPI.sp vx.layer).chart vx
  have := vx.charted.t0
  have := ev.charted.t0
  have := ev.charted.noetherian
  have := ev.charted.quasiSober
  let pool (i : Pass r f J) : Set E.space.Pt := Set.range (ptMap (enter i.a).map)
  have closed (i) : IsClosed (pool i) :=
    (proper (enter i.a) pc i.valid ev).universallyClosed.isClosed_range
  have cover (q : E.space.Pt) (e : ptMap u.map q = x) : ∃ i, q ∈ pool i := by
    obtain ⟨_,a,h,m,j⟩ := t q e
    exact ⟨⟨_,h,a,j⟩,m⟩
  have op : IsOpenMap (ptMap u.map) :=
    ((f.broad_ram_sp v vx.layer).base (pb.isPullback ..).flip).isOpenMap
  obtain ⟨I,hi⟩ := crowd (continuous_ptMap _) op pool closed cover
  obtain ⟨Y,c,j,b,pos,e⟩ := scoop body (V := ⟨P,r⟩) v reads
  apply descend g c pos
  refine Rig.Smolders.cover (ι := I) (t := fun i => ptMap b.map ⁻¹' pool i.val) ?_ ?_
  · intro y sy
    have hy : ptMap u.map (ptMap b.map y) ∈ closure {x} := by
      rw [← ptMap_comp,e]
      exact sector_closure sy
    obtain ⟨i,m,d⟩ := Set.mem_iUnion₂.mp (hi hy)
    exact Set.mem_iUnion.mpr ⟨⟨i,m⟩,d⟩
  rintro ⟨i,_⟩
  change Y.Smolders (ptMap b.map ⁻¹' Set.range (ptMap (enter i.a).map)) _
  rw [← east_range]
  apply bank g (valid_cross _ _ pc i.valid (valid Y) ev) _ body
  have h := ash v i.test
  let w : Walk (spool r i.Z) (spool Y.r (cross (enter i.a) b)) :=
    ⟨_,j.reads,west (enter i.a) b⟩
  have k : collect (enter i.a) (collect u J) = collect i.a J := by
    rw [← collect_trans, collect_congr ((enter i.a).trans u) i.a rfl]
  rw [collect_congr c.special (b.trans u) e.symm, collect_trans,
    ← cross_class, k]
  exact h.map _ fun _ p => Glows.pull p w


public theorem stageLawProof [LandAPI S] [ShelterAPI S] (g : A.Armed) (body : A.Body) :
    StageLaw X :=
  ⟨sound g body,strict⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke
