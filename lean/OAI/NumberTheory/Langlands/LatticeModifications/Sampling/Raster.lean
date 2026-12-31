module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PowBadge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw

/-! # Matching a label to a coarse badge -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Wall UFrame _root_.CategoryTheory AG Filter _root_.Topology MulOpposite
open scoped Pallet
attribute [local instance] externalAlg

class Raster (R : Roster) : Prop where
  transitive {S : Shape R} {A : R.Alg} [PerfectRing A R.p] [IsDomain A] {b c : Badge S A} :
    b.data = c.data → ∃ j : R.JAll, j • b = c
  unique {S : Shape R} {O : Layer S} {A B : R.Alg}
    (v : O.Valid) (ha : VClosed A) (hb : VClosed B) (f : A ⟶ B) (hf : IsLocalHom f.hom)
    {x y : O.sp A}
    (e : O.spBase.app x = O.spBase.app y)
    (e' : O.sp.map f x = O.sp.map f y) : x = y

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}
         {I : Type} (U : UFrame I)

lemma matching_pow [Raster R] [S.OrbitLaw] (y : S.atlas ⊤ (PowAlg I (baseAlg R.k)))
    (b : I → Badge S (baseAlg R.k))
    (ey : ∀ i, (S.atlas ⊤).map (proj _ i) y = (b i).data)
    (c : Badge S (U.up (baseAlg R.k)))
    (ec : (S.atlas ⊤).map (U.ult _) y = c.data) :
    ∃ a : Badge S (PowAlg I (baseAlg R.k)), a.data = y ∧ a.map (U.ult _) = c := by
  obtain ⟨m,l,h⟩ := Shape.OrbitLaw.clear (S := S)
  have hb : VClosed (baseAlg R.k) := VClosed.field R.k
  choose z ez hz using fun i =>
    h ⊤ le_top hb (b i).data (fun P => S.mem_fog ⊤ (b i) P)
  obtain ⟨a,ea,-⟩ := pow_badge y z (by intro i; rw [ez,ey]) hz
  have : IsDomain (U.up (baseAlg R.k)) := by change IsDomain (U.H R.k); infer_instance
  obtain ⟨j,ej⟩ := Raster.transitive (show (a.map (U.ult _)).data = c.data by
    rw [Badge.map_data,ea,ec])
  exact ⟨j • a,ea,by rw [Badge.map_smul,ej]⟩

lemma rep_pick {D : Setting R} (r : Reading D O) (a : Badge S (PowAlg I (baseAlg R.k)))
    {ds : I → D.Stone} {d} (hd : Tendsto ds U.f (𝓝 d)) :
    U.Rep (r.pick (a.map (U.ult _)).inspector d)
      (fun i => r.pick (a.map (proj _ i)).inspector (ds i)) := by
  refine ⟨r.pick a.inspector d,by rw [r.map,Badge.map_inspector],?_⟩
  filter_upwards [hd.eventually ((r.lc a.inspector (r.pick a.inspector d)).mem_nhds
    (Set.mem_ofPred.mpr rfl))] with i hi
  rw [← Set.mem_ofPred.mp hi,r.map,Badge.map_inspector]

lemma matching_event [Raster R] [S.OrbitLaw] {D : Setting R} {r : Reading D O}
    (v : O.Valid) (exact_sp : U.RepExact (baseAlg R.k) O.sp)
    (y : S.atlas ⊤ (PowAlg I (baseAlg R.k)))
    (x : I → RootPt Y (baseAlg R.k)) (ds : I → D.Stone)
    (hx : ∀ i, (S.atlas ⊤).map (proj _ i) y = (x i).badge.data)
    (ex : ∀ᶠ i in U.f, ds i ∈ (x i).event r)
    {A : R.Alg} [PerfectRing A R.p] (ha : VClosed A)
    {f : A ⟶ U.up (baseAlg R.k)} (hf : IsLocalHom f.hom)
    (z : RootPt Y A)
    (hz : (S.atlas ⊤).map (U.ult _) y = (z.badge.map f).data)
    (rep : U.Rep (Y.map.app (Y.space.map f z.pt)) (fun i => Y.map.app (x i).pt)) :
    ∃ (a : Badge S (PowAlg I (baseAlg R.k))) (j : I → R.JAll) (d : D.Stone),
      a.data = y ∧ a.map (U.ult _) = z.badge.map f ∧
      (∀ i, a.map (proj _ i) = (j i)⁻¹ • (x i).badge) ∧
      Tendsto (fun i => op (j i) • ds i) U.f (𝓝 d) ∧ d ∈ z.event r := by
  obtain ⟨a,ay,az⟩ := matching_pow U y _ hx _ hz
  choose j hj using fun i =>
    Raster.transitive (show (a.map (proj _ i)).data = (x i).badge.data by rw [Badge.map_data,ay,hx])
  let u := U.ultra.map fun i => op (j i) • ds i
  have lim : Tendsto (fun i => op (j i) • ds i) U.f (𝓝 u.lim) := u.le_nhds_lim
  refine ⟨a,j,u.lim,ay,az,fun i => (inv_smul_eq_iff.mpr (hj i).symm).symm,lim,?_⟩
  refine Raster.unique v ha ((VClosed.field R.k).ultra U) f hf ?_ ?_
  · rw [r.base]; exact z.low
  rw [← Y.map.naturality,r.map,Badge.map_inspector,← az]
  refine (exact_sp.eq_iff (rep_pick U r a lim) rep).mpr ?_
  filter_upwards [ex] with i hi
  rw [← r.shift,← Badge.smul_inspector,hj]
  exact hi

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
