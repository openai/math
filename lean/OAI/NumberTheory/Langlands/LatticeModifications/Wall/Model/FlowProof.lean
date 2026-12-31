module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Flow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Slipstream

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
open AG Space

variable {R : Roster} {S : Shape R} {T U : Trait S} {O O' : Layer S}
  {M : Model O T} {N : Model O' U}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  [ECyAPI R.k] [ChartDimAPI R.k]
  (a : N.Map M)
  {β : Op (S.forget a.layer.le)}

omit [Orientation R.k] [Good (pt R.k)] in
private lemma cap_bare {X : Space R.k} {d : ℤ} (hx : Charted X)
    (hd : DimLE X d) (z : ECy X d) :
    ECy.cap ((Payload.bare R.k).op.base (.id_vert (toPt X))) d z = z := by
  change ECy.cap ((Op.unit _).base (.id_vert (toPt X))) d z = z
  rw [Op.unit_base]
  refine ECy.ext ?_
  intro U u hu
  have := hu.good
  have h : (Op.unit X).HasDegree (d-d) := (sub_self d).symm ▸ Op.unit_degree _
  rw [ECy.eval_cap hx hx (PQPProper.of_isIso _).rep hd h hu (.id_vert _), Op.unit_act]

lemma flow [SlipstreamAPI R]
    (r : a.layer.Rises)
    (v : M.Valid) (hl : 0 < O.level)
    (hs : Charted M.special.space) (hd : DimLE M.special.space (O.fdim S.dim))
    {θ : M.farm.Current S.dim} (hp : ECy.push M.map θ = O.streamWater)
    (ha : a.layer.e = 1) (hv : N.skiff.Valid) (hr : S.RiseOp a.layer.le β) :
    a.Flow (Category.id_comp M.special.map) β (M.farm.deposit S.dim θ) := by
  let s := pb.isPullback a.layer.sp M.special.map
  obtain ⟨p,_,d,h⟩ := hv.transfer v hl hd hp a.layer ha hr a.map a.over
    (.id_horiz _) s (a.delta (Category.id_comp _)) rfl a.comm rfl
  refine ⟨p,r.room.charted s hs,d,h.trans ?_⟩
  exact congrArg ((a.layer.spTether β).app s _) (cap_bare hs hd _)

lemma Map.Flow.post (r : a.layer.Rises)
    (hs : Charted M.special.space) (hd : DimLE M.special.space (O.fdim S.dim))
    (hr : S.RiseOp a.layer.le β)
    {z} (f : a.Flow (Category.id_comp M.special.map) β z)
    {Y : Space R.k} {g : M.special.space ⟶ Y} {b : Y ⟶ O.sp}
    (w : g ≫ b = M.special.map)
    (c : Charted Y) (d : DimLE Y (O.fdim S.dim))
    (p : PQPProper g) :
    a.Flow w β (ECy.push g z) := by
  let s := pb.isPullback a.layer.sp b
  let t := pb.isPullback a.layer.sp M.special.map
  let g' := pb.lift (pb.fst a.layer.sp M.special.map) (pb.snd .. ≫ g)
    ((show _ = _ ≫ b by rw [Category.assoc,w,t.w]))
  have u : IsPullback g' (pb.snd ..) (pb.snd ..) g :=
    .of_right (by rw [w]; exact t) rfl s
  have e : O.fdim S.dim - O'.fdim S.dim = S.overhead O.level - S.overhead O'.level :=
    add_sub_add_right_eq_sub ..
  have c' := r.room.charted s c
  have d' := r.room.dim s c d
  rw [← e, sub_sub_cancel] at d'
  refine ⟨f.proper.comp (p.base u.flip), c', d', ?_⟩
  have k := ((r.valid hr.degree).rule s u c c' hs f.charted).push
    d d' hd f.dim e p z
  rw [Cup.Tether.app_congr _ (u.paste_horiz s) t w rfl, ← f.push,
    ← ECy.push_comp f.proper (p.base u.flip)] at k
  exact k.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
