module

public import OAI.NumberTheory.Langlands.AG.AmpleAPI

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Ration
public import OAI.NumberTheory.Langlands.AG.ToastTuple
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Socket
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Desert
public import OAI.NumberTheory.Langlands.AG.Cup.Shift.JointShift
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Clipped crossing degrees
-/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll

open AG Space GD

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {l l' m : ℕ} {k : S.Fits m l}
  {A : Ordnance S} {M : Model (Layer.plain S 1) A.T}
  {B : Ordnance r.dst} {p : r.Roll A M B l l'}
  {e : r.Hot → EStamp M.gd} {k' : r.dst.Fits m l'}
  (w : p.Wake e k k')

variable {O : Layer S} {T : Trait S} {N : Model O T}


private lemma tapped :
    ∃ F : (r.rod k).gd.Map (Layer.plain S l).spAct.gd bedMap,
      F.Cart ∧ w.tab.arr ≫ F.arr = p.spool.special.gdMap.arr := by
  let Q := Layer.plain S l
  have c : Q.spBaseMap.Cart := Q.equivariant_spBase.actor_cart
  obtain ⟨F,hF⟩ := c.factor (r.rod k).dryMap bedMap rfl
  refine ⟨F, Map.Cart.of_trans
    ((Map.cart_congr (F.trans Q.spBaseMap) _ rfl hF).mpr (r.rod k).cart) c, c.sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hF]
    exact congrArg Map.arr (p.spool.special.equivariant.gd_trans Q.equivariant_spBase)
  · rw [Category.assoc, F.square_src, ← Category.assoc, w.tab.square_src,
      Category.assoc,w.bed,p.spool.special.gdMap.square_src]


private lemma tapped_more (a : N.Map p.spool)
    (F : (r.rod k).gd.Map (Layer.plain S l).spAct.gd bedMap)
    (h : w.tab.arr ≫ F.arr = p.spool.special.gdMap.arr) :
    N.special.gdMap.arr ≫ a.layer.sp_equivariant.map.arr = (w.traceMap a).arr ≫ F.arr := by
  change _ = (a.special.gdMap.arr ≫ w.tab.arr) ≫ F.arr
  rw [Category.assoc,h]
  have b := N.special.equivariant
  have c := a.layer.sp_equivariant
  have d := a.special.equivariant
  have e := p.spool.special.equivariant
  exact (congrArg Map.arr (b.gd_trans c)).symm.trans
    (((b.trans c).gd_congr (d.trans e) a.special.over.symm).trans
      (congrArg Map.arr (d.gd_trans e)))

variable [ChartDimAPI R.k] [CourtyardAPI R.k]

omit [CourtyardAPI R.k] in
private lemma stage [AmpleAPI] [TileAPI R.k]
    [NeZero l] (reeds : r.Reeds) (soc : S.Socket l)
    (uc : UniversallyClosed (r.pane m))
    (L : ELine (r.canalGD m)) (ha : RelAmple (r.pane m) L.val) :
    Cup.Stage (S.gd l) (r.rod k).gd (pb.snd ..) ∧ Cup.port (r.rod k).gd = ⊤ := by
  have X := (reeds.size k).1.charted
  have A := ha.base (r.rod k).sq
  have C := (r.rod k).cart
  have T := soc.tiled.transfer soc.base _ C X (L.pull (r.rod k).eyeMap)
    (TileAmple.of_relAmple A soc.base.obj X _)
  exact ⟨⟨X, ⟨reeds.rep.base (pb.isPullback ..), A.separated, uc.base (r.rod k).sq⟩,_, C⟩,
    T.port_eq_top (soc.base.pull _ C X)⟩


variable [NeZero l] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  [Good (pt R.k)] [Crossing R.p R.k R.n R.E]

variable [AmpleAPI] [TileAPI R.k] [ECyAPI R.k] [CycleAPI R.k] [FlatAPI R.k] [EulerAPI R.k]
  [CarrierAPI R.k] [Cup.API R.k] [S.WeightLaw] [RiseAPI R] [S.RateAPI]

public lemma ration (reeds : r.Reeds) (lens : Lens w) (soc : S.Socket l)
    (uc : ∀ z : r.Hot, UniversallyClosed (z.pane m))
    (ha : ∀ z : r.Hot, ∃ L : ELine (z.canalGD m), RelAmple (z.pane m) L.val) :
    Ration w := by
  have uc : UniversallyClosed (r.pane m) := Space.pi.map_stable
    (fun f => UniversallyClosed f)
    (fun _ _ => ClosedImm.universallyClosed (.of_isIso _))
    UniversallyClosed.comp (fun h s => h.base s) uc
  obtain ⟨L,ha⟩ := relAmple_tuple ha
  obtain ⟨X,dim⟩ := reeds.size k
  obtain ⟨st,port⟩ := stage (k := k) reeds soc uc L ha
  obtain ⟨_,CY,-,c,-,h⟩ := lens
  refine ⟨S.atlas_pqp _, X,dim,st,port,CY,c,?_⟩
  intro O T N a ae valid D read ν bal ls len s t ht
  have t1 : Cup.Ticket _ (S.overhead l) (S.rawDim l) _ _ ls :=
    ⟨st,dim,by rw [len],by simp [port]⟩
  let Q := Layer.plain S l
  have : NeZero Q.level := inferInstanceAs (NeZero l)
  have : NeZero O.level := ⟨valid.high.ne'⟩
  obtain ⟨q,read₀⟩ : Q.Valid ∧ Nonempty (Reading D Q) := Layer.desert ..
  let b := read₀.some
  obtain ⟨F,cF,eF⟩ := tapped w
  have sq : IsPullback (bedMap (r:=r) (k := k)) (𝟙 _) Q.spBase (pb.snd ..) :=
    .of_vert_isIso ⟨rfl⟩
  have t2 : Cup.Ticket Q.spAct.gd (S.overhead l) (S.rawDim l) _ bedMap ls :=
    ⟨⟨X.charted,t1.proper.base sq.flip,F,cF⟩,dim,t1.len,t1.port⟩
  have bv := (RateAPI.rated b q bal).valid
  have step := (RateAPI.raw b q bal).cup (S.weight l).valid bv sq t1 t2.toStage
    (GD.refl _) (n' := S.rawDim l) (sub_self _ |>.trans (sub_self _).symm) (ECy.clip s CY)
  erw [Cup.Tether.app_etale,ECy.pull_id] at step
  have f := ((h N a ae valid).2 _ (RateAPI.rises a.layer.le)).2
  have step' := (RateAPI.rise q valid.layer (a.layer.reads_plain read b) bal).pitch_clip bv
    (RateAPI.rated read valid.layer bal).valid a.layer.sp_equivariant.map F N.special.gdMap
    (w.traceMap a) cF N.special.equivariant.actor_cart
    (by rw [Category.assoc (a.special.map), w.bed]; exact a.special.over.symm)
    (tapped_more w a F eF)
    t2 valid.fertile.stage.charted valid.fertile.spdim
    (show S.overhead l + _ - (S.overhead O.level + _) = _ from add_sub_add_right_eq_sub ..)
    f.proper f.push (a.layer.rises q valid.layer (NeZero.pos _)).room s t ht
  rw [step',one_mul]
  rw [show ls.map (linePull (GD.refl _)) = ls from
    List.map_id'' linePull_refl _] at step
  exact step

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll
