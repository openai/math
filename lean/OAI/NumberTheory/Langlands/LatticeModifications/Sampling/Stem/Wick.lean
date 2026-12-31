module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Billing
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.WingDry
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stem

open Langlands

/-! ## Wick -/

/-! # Stem with isolated coordinates -/

@[expose] public noncomputable section

open Langlands.AG Space Wall Shape _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d}
  (p : Stem H)

structure Wick : Prop where
  centered : p.raw.Centered
  isolated (P : PrimeSpectrum p.face.A) (hp : P ≤ pin p.site)
      (ht : p.raw.t ∈ P.asIdeal)
      (hw : ∀ i, p.raw.w i ∈ P.asIdeal)
      (hs : ∀ i, p.raw.S i ∈ P.asIdeal) :
    pin p.site ≤ P

abbrev center := p.root.badge.low O.level

omit [NeZero O.level] in
lemma data_sp (Y : Deck O σ) : Y.spIncl ≫ dataMap Y = Y.special.base := by
  rw [dataMap, ← Category.assoc, Y.cart.w]
  rfl

lemma data_here : (dataMap Y).app (p.face.point p.site) = p.center := by
  rw [p.here,← comp_app,data_sp]
  exact p.root.low.symm

def squalls : Spec p.face.A ⟶ R.meadow (S.Wing O.level) :=
  ofPoint p.mast ≫ squall _

def body : Spec p.face.A ⟶ R.meadow S.Rung :=
  ofPoint p.mast ≫ prod.fst

lemma data : ofPoint p.face.x ≫ dataMap Y =
    ofPoint p.mast ≫ billowAtlas p.center := by
  rw [ofPoint_comp,ofPoint_comp]
  exact congrArg ofPoint p.align.symm

set_option backward.isDefEq.respectTransparency.types false in
lemma mast_start : (ofPoint p.mast).app p.site = billowStart p.center := by
  have := (billow_open p.center).mono
  apply app_injective (billowAtlas p.center)
  rw [billow_at, ← comp_app, ← p.data]
  exact p.data_here

lemma squalls_start : p.squalls.app p.site = fun _ => 0 := by
  erw [squalls, comp_app, mast_start, squall_start]

lemma body_start : p.body.app p.site = fun _ => 0 := by
  erw [body, comp_app, mast_start]
  rfl

lemma w_eval {B} (f : p.face.A ⟶ B) (i) :
    f (p.raw.w i) = core.proj R.p _ (p.squalls.app f i) := by
  change _ = core.proj R.p _ ((squall _).app ((billow _).map f p.mast) i)
  rw [Hom.naturality]
  exact ConcreteCategory.congr_hom (core.map_proj R.p f).symm _

lemma z_eval {B} (f : p.face.A ⟶ B) (i) :
    f (p.raw.z i) = core.proj R.p _ (Sum.elim (p.body.app f)
      (Y.vec.app (p.face.point f)) (p.e i)) := by
  change f (core.proj R.p _ (Sum.elim p.mast.1 (Y.vec.app p.face.x) (p.e i))) = _
  rw [Face.point,Y.vec.naturality]
  cases p.e i <;> exact ConcreteCategory.congr_hom (core.map_proj R.p f).symm _

lemma t_eval {B} (f : p.face.A ⟶ B) :
    f p.raw.t = core.proj R.p _ (Y.t.app (p.face.point f)) := by
  rw [Face.point,Y.t.naturality]
  exact ConcreteCategory.congr_hom (core.map_proj R.p f).symm _

lemma centered (hy : Y.Firm d) (h : H.Proper (S.overhead O.level)) (still : StillCenter s) :
    p.raw.Centered := by
  obtain ⟨ht,hs⟩ := p.face.step_values hy h p.site p.here le_rfl p.endPt
  refine ⟨ht,fun i => ?_, fun i => ?_, hs⟩
  · change p.site _ = _
    rw [w_eval, squalls_start]
    exact map_zero (core.proj ..).hom
  · have hz := still _ (GD.Pixel.le_iff.mp (H.sub d) p.endPt)
    change p.site _ = _
    rw [z_eval,body_start,p.here,show Y.vec.app _ = _ from funext hz]
    cases p.e i <;> exact map_zero (core.proj ..).hom

set_option backward.isDefEq.respectTransparency.types false in
private lemma feather (P : PrimeSpectrum p.face.A) (hw : ∀ i, p.raw.w i ∈ P.asIdeal)
    (i) : feathers p.center p.face.toPane i ∈ P.asIdeal := by
  obtain ⟨B,_,g,o⟩ := exists_perfect_homeomorph R.p (residueAlg P)
  obtain ⟨r,hr⟩ := o.surjective ⊥
  let f := toResidue P ≫ g
  have e : p.squalls.app f = fun _ => 0 := by
    funext j
    apply (ConcreteCategory.bijective_of_isIso (core.proj ..)).injective
    have k : toResidue P (p.raw.w j) = 0 :=
      show _ ∈ (primeMap (toResidue P) ⊥).asIdeal by rw [primeMap_toResidue]; exact hw j
    rw [← w_eval,ConcreteCategory.comp_apply,k,map_zero]
    exact (map_zero (core.proj R.p B).hom).symm
  have ep : primeMap f r = P := by rw [primeMap_comp,hr,primeMap_toResidue]
  rw [← ep]
  change f (feathers p.center p.face.toPane i) ∈ r.asIdeal
  rw [feathers_map]
  change core.proj R.p _ ((wing p.center).app
    ((ofPoint p.face.x ≫ dataMap Y).app f) i) ∈ r.asIdeal
  rw [p.data,comp_app,(wing_squall_zero p.center _).mpr e]
  simpa only [map_zero] using r.asIdeal.zero_mem

variable [ChartDimAPI R.k]

private lemma start [Finite σ] (hy : Y.Firm d)
    (x : RootPt Y.special R.home) (hx : point x.pt ⊥ ∈ (H.step d).set) :
    ∃ p : Stem H, p.root = x := by
  let c := x.badge.low O.level
  let m := billowAtlas c
  let g := dataMap Y
  let t : pb m g R.home :=
    ⟨(billowStart c,Y.spIncl.app x.pt), by
      change (billowAtlas c).app _ = (dataMap Y).app (Y.spIncl.app x.pt)
      rw [billow_at,← comp_app,data_sp]
      exact x.low⟩
  have oi := (billow_open c).base (pb.isPullback m g)
  have ht := ChartedAPI.Charted_openImm hy.charted oi
  obtain ⟨a,ha⟩ := Pane.exists_pane ht (ratPt t)
  rw [Pane.range,←range_ptMap_ofPoint] at ha
  obtain ⟨f,ef⟩ := a.chart.charted.exists_ratPt_lift ht ha
  let b : Pane Y.space :=
    ⟨a.A,(pb.snd m g).app a.x,by
      rw [← ofPoint_comp]
      exact ⟨a.chart.domain,ChartedAPI.etale_comp a.chart.etale oi.etale⟩⟩
  have e : Y.space.map f b.x = Y.spIncl.app x.pt :=
    congrArg (pb.snd m g).app ef
  obtain ⟨q,z,u,_,hq,hz⟩ := Face.exists_face_from H hy _ b f e
  have card : Nat.card (Fin d) = Nat.card (S.Rung ⊕ σ) := by
    rw [Nat.card_fin,Nat.card_sum]
    exact hy.hd
  let y := (pb m g).map u a.x
  let := Fintype.ofFinite σ
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at card
  exact ⟨⟨Fintype.equivOfCardEq card,x,hx,q,z,hz,y.val.1,y.property.trans
      (congrArg g.app hq)⟩,rfl⟩

variable [WingIsolation R] [MeadowQP R.toGround] [RoomLaw R]

lemma wick [Finite σ] (hy : Y.Firm d) (h : H.Proper (S.overhead O.level))
    (still : StillCenter s)
    (x : RootPt Y.special R.home) (hx : point x.pt ⊥ ∈ (H.step d).set) :
    ∃ p : Stem H, p.root = x ∧ p.Wick := by
  obtain ⟨a,rfl⟩ := start hy x hx
  obtain ⟨w,c⟩ := wingTrim _ hy h a.face a.site a.data_here
    (isClosed_cutBy a.face.closed_clock (feathers a.center a.face.toPane)) (fun _ => id) le_rfl
  rw [Nat.sub_self] at c
  let b := {a with face := ⟨a.face.toPane,w⟩}
  refine ⟨b,rfl,b.centered hy h still,?_⟩
  intro P hp ht hw hs
  have := c P ⟨⟨ht,b.feather P hw⟩,hs⟩ hp
  exact Order.coheight_eq_zero.mp (le_bot_iff.mp this) hp

end

/-! ## Cowl -/

/-! The pane at generic and special fibres. -/

attribute [local instance_reducible] raw
@[expose] public noncomputable section

open Langlands.AG Space Wall Shape _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d}
  (p : Stem H)

abbrev X := Spec p.face.A

abbrev enter : p.X ⟶ Y.space := ofPoint p.face.x

lemma ts_eq : p.raw.ts = Y.timeSec.pull p.enter := by
  ext A x
  exact p.t_eval x

/-- Generic fibre of the stem's pane. -/
abbrev U := (p.X.onSet p.raw.ts.zeroSetᶜ).space

abbrev j : p.U ⟶ p.X := (p.X.onSet _).ι

abbrev openEnter : p.U ⟶ Y.space := p.j ≫ p.enter

lemma complement : Set.range (ptMap p.j) = p.raw.ts.zeroSetᶜ :=
  range_ptMap_onSet _

lemma open_j : OpenImm p.j :=
  openImm_onSet (p.raw.ts.isClosed_zeroSet (QC.unit_isLine _).isBundle).isOpen_compl

lemma ts_zero : p.raw.ts.zeroSet = ptMap p.enter ⁻¹' Y.timeSec.zeroSet :=
  (congrArg QC.Sec.zeroSet p.ts_eq).trans (Y.timeSec.zeroSet_pull p.enter)

lemma times (hy : Y.Firm d) : p.raw.ts.zeroSetᶜ = ptMap p.enter ⁻¹' Y.generic := by
  rw [hy.generic, ts_zero]
  rfl

lemma range_openEnter (hy : Y.Firm d) : Set.range (ptMap p.openEnter) ⊆ Y.generic := by
  rintro _ ⟨x,rfl⟩
  have : ptMap p.j x ∈ ptMap p.enter ⁻¹' Y.generic := by
    rw [← p.times hy, ← complement]
    exact Set.mem_range_self _
  rw [openEnter,ptMap_comp]
  exact this

lemma dense_j (hy : Y.Firm d) : DenseRange (ptMap p.j) := by
  have h := p.face.chart.etale.smooth
  rw [DenseRange,complement,times p hy]
  exact hy.dense.preimage (h.flat.isOpenMap h.locallyFinitePresentation)

lemma chart_open [ChartedAPI R.k] : PQPChart p.openEnter :=
  ⟨p.face.chart.domain.openImm p.open_j,
   ChartedAPI.etale_comp p.open_j.etale p.face.chart.etale⟩

/-- Special fibre of the pane. -/
abbrev Z := pb Y.spIncl p.enter

abbrev i : p.Z ⟶ p.X := pb.snd ..

abbrev sp : p.Z ⟶ Y.special.space := pb.fst ..

lemma square : IsPullback p.sp p.i Y.spIncl p.enter := pb.isPullback ..

lemma range_i (hy : Y.Firm d) : Set.range (ptMap p.i) = p.raw.ts.zeroSet := by
  rw [p.square.flip.range_ptMap,hy.range,ts_zero]

def z : p.Z R.home := ⟨(p.root.pt,p.site),p.here.symm⟩

def hereZ : pt R.k ⟶ p.Z := (ptIso _).hom ≫ ofPoint p.z

lemma here_i : p.hereZ ≫ p.i = p.raw.site := rfl

lemma closed_i [ChartedAPI R.k] (hy : Y.Firm d) : ClosedImm p.i :=
  ChartedAPI.closed_base hy.closed p.square

lemma chart_sp [ChartDimAPI R.k] (hy : Y.Firm d) : PQPChart p.sp :=
  p.face.chart.base
    (ChartedAPI.PQPRep_of_immersion hy.sp hy.charted (ChartDimAPI.closed_immersion hy.closed))
    p.square

lemma pin_site : ptSpec p.face.A (bpt p.raw.site) = pin p.site := by
  rw [Bulb.Raw.site,bpt_comp,ptSpec_ptMap]
  exact congrArg (primeMap p.site) (Subsingleton.elim ..)

private lemma vanish {B : Space R.k} (f : p.X ⟶ B) (s : (QC.unit B).Sec) (v : p.face.A)
    (e : ∀ {A} (u : p.face.A ⟶ A), s.eval (f.app u) = u v) (a : p.X.Pt) :
    ptMap f a ∈ s.zeroSet ↔ v ∈ (ptSpec _ a).asIdeal := by
  obtain ⟨P,rfl⟩ := (ptSpec _).symm.surjective a
  erw [Homeomorph.apply_symm_apply,ptSpec_symm_apply,← point_toResidue,ptMap_point,s.zeroSet_field,e]
  change toResidue P v = 0 ↔ _
  exact (show v ∈ (primeMap (toResidue P) ⊥).asIdeal ↔ _ from
    by rw [primeMap_toResidue])

lemma time_zero (a : p.X.Pt) : a ∈ p.raw.ts.zeroSet ↔ p.raw.t ∈ (ptSpec _ a).asIdeal := by
  simpa using! p.vanish (𝟙 _) p.raw.ts p.raw.t (fun _ => rfl) a

private def wires : Bulb.J (S.Wing O.level) (Fin d) → p.face.A :=
  Sum.elim p.raw.w p.raw.S

private lemma wires_zero (h : p.Wick) (a : p.X.Pt)
    (e : ptMap p.raw.cut a = ptMap p.raw.cut (bpt p.raw.site)) (k) :
    p.wires k ∈ (ptSpec _ a).asIdeal := by
  let s : (QC.unit (R.unitFlat (Bulb.J (S.Wing O.level) (Fin d)))).Sec :=
    ⟨fun x => x.2 k,by rintro _ _ _ _ _ rfl; rfl⟩
  have v := p.vanish p.raw.cut s (p.wires k) (fun _ => rfl)
  rw [← v,e,v,p.pin_site]
  cases k
  · exact h.centered.2.1 _
  · exact h.centered.2.2.2 _

lemma iso [ChartDimAPI R.k] (hy : Y.Firm d) (h : p.Wick) :
    IsolatedAt (p.i ≫ p.raw.cut) p.hereZ := by
  have := p.face.noeth
  obtain ⟨s,o,m,l⟩ := isolate_closed (isClosed_cutBy p.face.closed_clock p.wires)
    (pin p.site) (by
      intro q hq gen
      have a := (PrimeSpectrum.le_iff_specializes ..).mpr gen
      have eq := a.antisymm (h.isolated q a hq.1
        (fun i => hq.2 (.inl i)) (fun i => hq.2 (.inr i)))
      rw [eq,PrimeSpectrum.isClosed_singleton_iff_isMaximal]
      exact PrimeSpectrum.isMax_iff.mp (pin_max _))
  refine ⟨_,(o.preimage (ptSpec _).continuous).preimage (continuous_ptMap p.i),
    show ptSpec _ _ ∈ s by rwa [← bpt_comp,here_i,p.pin_site],?_⟩
  intro u hu e
  apply (p.closed_i hy).pt.injective
  apply (ptSpec _).injective
  rw [← bpt_comp,here_i,p.pin_site]
  refine l _ hu ⟨(p.time_zero _).mp ((p.range_i hy).subset (Set.mem_range_self u)),
    p.wires_zero h _ ?_⟩
  rw [← ptMap_comp,e,ptMap_comp,← bpt_comp,here_i]

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stem
