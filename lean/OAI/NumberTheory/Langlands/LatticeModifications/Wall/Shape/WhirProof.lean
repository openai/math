module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Whir
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cross
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis
public import OAI.NumberTheory.Langlands.AG.ChowBuild
public import OAI.NumberTheory.Langlands.AG.LocalEtale
public import OAI.NumberTheory.Langlands.AG.LocalPush

/-! Wing numbers isolate on thin spaces with action, and
are chart-independent by étale local degree. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open Langlands

open Langlands.AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {l : ℕ} [NeZero l] {X Y U V : Space R.k}
  {f : X ⟶ S.atlas l}

variable [ChartDimAPI R.k]

private lemma whir_cart [MeadowQP R.toGround] [WingIsolation R] [RoomLaw R]
    (hx : Charted X) (hd : DimLE X (S.overhead l))
    {G : GD X} {F : G.Map (S.gd l) f} (h : Cup.Cart F) :
    S.Whir f := by
  obtain ⟨Q,hQ,-⟩ := S.action_cart h
  refine ⟨hx, fun x => ?_⟩
  unfold IsolatedAt
  apply wing_narrow hx hQ (f.app x) (bpt (spot x)) ?_ isClosed_univ
    (fun _ => Iff.rfl) ?_ |>.imp
    (fun _ h => ⟨h.1,h.2.1,fun v a => h.2.2 v a trivial⟩)
  · rw [spot_bpt,beneath,ptMap_ratPt]
  intro v _
  rw [S.overhead_eq] at hd
  exact WithBot.coe_le_coe.mp ((dimCl_le_dim v).trans hd)

private lemma through (hx : Charted X) (x : X (baseAlg R.k)) :
    ∃ (U : Space R.k) (u : U ⟶ X), PQPChart u ∧ ∃ y, u.app y = x := by
  obtain ⟨U,u,hu,s⟩ := hx.atlas
  exact ⟨_,u,hu,hu.charted.exists_ratPt_lift hx (s _)⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [EtaleModelAPI R.k] [QPFlatAPI R.k] [FlatBasic R.k] [ChartPullFlat R.k]
  [ChartChowAPI R.k] [LocalDegreeAPI R.k]
  [Ground.Basis R.toGround] [ChowPointAPI R.k]

private lemma step (w : S.Whir f) {u : U ⟶ X} (hu : PQPChart u) {v : V ⟶ X} (hv : PQPChart v)
    {a : V ⟶ U} (ha : a ≫ u = v)
    (z : ECy X (S.overhead l)) {x : X (baseAlg R.k)} (y : V (baseAlg R.k)) (hy : v.app y = x) :
    localDegree ((v ≫ f) ≫ wing (f.app x)) (spot y)
      (ECy.eval v z) ((R.meadowOp _).eval (ptClass _)) =
    localDegree ((u ≫ f) ≫ wing (f.app x)) (spot (a.app y))
      (ECy.eval u z) ((R.meadowOp _).eval (ptClass _)) := by
  have hu' := hu.good
  have hv' := hv.good
  have hm := R.meadow_strong (S.Wing l)
  have gm := hm.rep (.id_horiz _)
  have he := hv.etale_of hu ha
  rw [← ECy.compat hv hu a ha,etPull_flat,← spot_comp]
  rw [← ha,Category.assoc,Category.assoc a]
  apply localDegree_etale he (hv.domain.bsmooth hu.domain he).flat ?_ _ ((pt_duality _).strong hm)
  rw [spot_comp,← hy,← ha]
  exact (w.chart hu).iso (a.app y)

private lemma chart (w : S.Whir f) {u : U ⟶ X} (hu : PQPChart u)
    (z : ECy X (S.overhead l)) (y : U (baseAlg R.k)) :
    S.wingNumber f z (u.app y) =
      localDegree ((u ≫ f) ≫ wing (f.app (u.app y))) (spot y)
        (ECy.eval u z) ((R.meadowOp _).eval (ptClass _)) := by
  let P (q : ℚ) := ∀ {V : Space R.k} (v : V ⟶ X), PQPChart v → ∀ t, v.app t = u.app y →
    q = localDegree ((v ≫ f) ≫ wing (f.app (u.app y))) (spot t)
      (ECy.eval v z) ((R.meadowOp _).eval (ptClass _))
  refine @Classical.epsilon_spec _ P ⟨localDegree ((u ≫ f) ≫ wing (f.app (u.app y))) (spot y)
    (ECy.eval u z) ((R.meadowOp _).eval (ptClass _)),?_⟩ _ u hu y rfl
  intro V v hv t e
  have s := pb.isPullback u v
  obtain ⟨p,rfl,rfl⟩ := s.exists_app y t e.symm
  have hc := (hv.base (hu.domain.rep w.charted u) s).comp hu.etale
  refine (step w hu hc rfl z p rfl).symm.trans ?_
  exact step w hv hc s.w.symm z p rfl

variable [ChowModelAPI R.k] [CycleAPI R.k]

private lemma push (w : S.Whir f) {u : Y ⟶ X} (hu : PQPProper u) (h : S.Whir (u ≫ f))
    (z : ECy Y (S.overhead l)) (x) :
    S.wingNumber f (ECy.push u z) x =
      ∑ᶠ y : Rf u x, S.wingNumber (u ≫ f) z y := by
  classical
  obtain ⟨U,a,ha,x,rfl⟩ := through w.charted x
  let p := pb.snd u a
  let b := pb.fst u a
  have s : IsPullback b p u a := pb.isPullback u a
  have hb := ha.base hu.rep s
  have hfin := (RatFin.of_comp h.fin).base s
  have hx := hfin x
  let := Fintype.ofFinite (Rf p x)
  have := ha.good
  have := hb.good
  have hm := R.meadow_strong (S.Wing l)
  have gm := hm.rep (.id_horiz _)
  have hi : IsolatedAt ((a ≫ f) ≫ wing (f.app (a.app x))) (spot x) := (w.chart ha).iso _
  rw [chart w ha, ECy.eval_push hu ha s,
      localDegree_push ((hu.base s).bproper_of_target ha.domain) hi
       (fun y : Rf p x => spot y.val)
       (fun y => by rw [spot_comp,y.prop]) ?_ ?_ _ ((pt_duality _).strong hm),
       ← finsum_comp_equiv (RatFin.baseEquiv s x), finsum_eq_sum_of_fintype]
  · apply Finset.sum_congr rfl
    intro y _
    change _ = S.wingNumber _ _ (b.app y.val)
    rw [chart h hb, ← Category.assoc b, s.w,
        ← comp_app b,← Category.assoc b,s.w]
    rw [Category.assoc p _ f, Category.assoc p,comp_app, y.prop,comp_app]
  · intro i j eq
    rw [Function.comp_apply,Function.comp_apply,spot_bpt,spot_bpt] at eq
    exact Subtype.ext (hb.charted.ratPt_injective eq)
  · simpa only [Function.comp_def,spot_bpt] using hfin.fiber hb.charted ha.charted x



public lemma whirAPI [MeadowQP R.toGround] [WingIsolation R] [RoomLaw R]
    (pull_graph : ∀ {X Y : Space R.k} {u : Y ⟶ X} (_ : MiniEtale u) {n} (z : ECy X n),
      ECy.PullGraph u z (ECy.pull u z)) :
    WhirAPI S := by
  refine ⟨fun l _ => ⟨fun hx hd _ _ h => whir_cart hx hd h,
    fun w _ hu z y => chart w hu z y, ?_, fun w _ hu h => push w hu h, ?_⟩⟩
  · intro X f w x
    obtain ⟨U,u,hu,y,rfl⟩ := through w.charted x
    have hm := R.meadow_strong (S.Wing l)
    have gm := hm.rep (.id_horiz _)
    have := hu.good
    exact ⟨(localDegree_lin _ _ ((pt_duality _).strong hm)).comp (ECy.eval u),
      fun z => (chart w hu z y).symm⟩
  intro X Y f w hy u hu z y
  obtain ⟨U,a,ha,x,rfl⟩ := through hy y
  rw [chart (w.mini hy hu) ha, pull_graph hu z a ha,← comp_app a u,chart w (hu ha),Category.assoc a]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
