module

public import OAI.NumberTheory.Langlands.Law.Hub
public import OAI.NumberTheory.Langlands.Law.Classic
import OAI.NumberTheory.Langlands.CollageAction
import OAI.NumberTheory.Langlands.Mixing

/-!
# From internal to projected optimum

Restrict the hub result on the box category to the unit slice. Internal pay
agrees with outdoor pay: acting back up gives back the rail, and on balanced
laws external and internal action have the same ranks.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Optim

open CategoryTheory.Langlands

open scoped Ac
open ActionA

variable {C A D : Ac.{0}} [Tensor A]

local notation "bo" => BoxAc.box C A
local notation "S" => BoxAc.action C A

private abbrev η (C A : Ac.{0}) [Tensor A] : AF C (bx C A) :=
  (BoxAc.box C A).right (tUnit A)

private def u (x : C) (a : A) :
    IsoA ((BoxAc.action C A) (η C A x) a) (packet x a) :=
  ((bo).left x).iso (tLUnit a)

private theorem u_nat {x y : C} {a b : A} (f : Mor x y) (g : Mor a b) :
    (S).map ((η C A).map f) g ≫ₐ (u y b).hom =
      (u x a).hom ≫ₐ (bo).map f g := by
  change (S).map ((bo).map f (aid (tUnit A))) g ≫ₐ (bo).map (aid y) (tLUnit b).hom =
    (bo).map (aid x) (tLUnit a).hom ≫ₐ _
  erw [BoxAc.action_map_box, ← BiAF.map_seq, ← BiAF.map_seq, Mor.seq_aid, Mor.aid_seq,
    tLUnit_nat]

private def restrictionIso {T : ActionA D A} (F : ModFun S T) :
    AI (BoxAc.eval T ((η C A).seq F)) F.toAF :=
  BoxAc.extendIso
    ⟨fun x a => (F.move (η C A x) a).trans (F.toAF.iso (u x a)), by
      intro x y a b f g
      change T.map (F.map ((η C A).map f)) g ≫ₐ (F.move _ _).hom ≫ₐ F.map (u _ _).hom =
        ((F.move _ _).hom ≫ₐ F.map (u _ _).hom) ≫ₐ F.map _
      rw [← Mor.seq_assoc,F.natural,Mor.seq_assoc,Mor.seq_assoc,← F.toAF.map_seq,
        ← F.toAF.map_seq,u_nat]⟩

variable (J : Hub (BoxAc.action C A))

private abbrev rest : Rail C J.cat := J.rail.pre (η C A)

private def railIso : Rail.JointIso ((rest J).spread J.action) J.rail :=
  .ofBox (restrictionIso J.L) (restrictionIso J.R) fun x a => by
    change J.action.map (J.bridge.app (η C A x)) (aid a) ≫ₐ
      (J.R.move _ _).hom ≫ₐ J.R.map (u _ _).hom =
      ((J.L.move _ _).hom ≫ₐ J.L.map (u _ _).hom) ≫ₐ J.bridge.app _
    rw [← Mor.seq_assoc]
    have h : J.action.map (J.bridge.app (η C A x)) (aid a) ≫ₐ (J.R.move _ _).hom =
        (J.L.move _ _).hom ≫ₐ J.bridge.app _ :=
      J.bridge.natural_move _ _
    rw [h,Mor.seq_assoc,Mor.seq_assoc]
    exact congrArg (_ ≫ₐ ·) (J.bridge.natural (u x a).hom).symm

private theorem transfer_pay [Tensor D] [Abel D] [Measured D]
    (Z : AF J.cat D) (j : TFun A D)
    (h : IsBalanced J.action (project Z j)) (o : PPObs (bx C A)) :
    o.pay (J.rail.post Z) = o.pay (((rest J).post Z).out j) := by
  have k := o.pay_same ((rest J).boxed A)
    ((balance_iff_box J.action Z j).mp h)
  have b : Rail.JointIso
      (((rest J).boxed A).post (indoors J.action Z))
      (((rest J).spread J.action.toBiAF).post Z) :=
    ((rest J).spread_box J.action.toBiAF).post Z
  rw [o.pay_iso b,o.pay_iso ((railIso J).post Z),o.pay_iso ((rest J).out_box Z j)] at k
  exact k

variable [Abel A] [Measured A]

private theorem side {L : TLaw (bx C A) A} {F : AF C A} (h : L = own (spin F)) :
    L.pull (η C A) = own F := by
  let i : AI ((η C A).seq (spin F)) F :=
    ⟨fun x => tRUnit (F x), fun f => tRUnit_nat (F.map f)⟩
  rw [h]
  exact observe_iso i (.refl _)

private theorem balanced (F : AF C A) :
    IsBalanced S (own (spin F)) :=
  outdoors_balanced F (.id A)

private theorem run_eq {B : Ac.{0}} (r : Rail C D) (Z : AF D B) :
    run ((track r.wire).seq Z) = r.post Z := rfl

public theorem restrict_peak
    [Serre.Available.{0}] [TensorMeasured A] [QLinear A] [AllLengths A]
    [Hub.API] (hs : HasSeed A) (M N : AF C A) :
    ∃ (I : Type) (U : UFrame I) (Z : AF (Edge C) (Step U A)), Crown M N Z := by
  obtain ⟨J,g,-⟩ := Collage.exists_good (ModFun.id S) (ModFun.id S)
  change Hub S at J
  obtain ⟨_,U,Z,T,z,h,l,r,c⟩ :=
    Hub.API.peak hs J g (spin M) (spin N) (balanced _) (balanced _)
  have e : descProj Z = T := z.observe
  subst T
  refine ⟨_,U,(track (rest J).wire).seq Z,
    ⟨⟨U.rankedDiag_scales A, ?_,?_⟩,?_⟩, z.pull (track (rest J).wire)⟩
  · rw [run_eq]; exact side l
  · rw [run_eq]; exact side r
  rw [run_eq]
  intro o d w
  exact (c o w).trans (transfer_pay J Z (U.rankedDiagT A) h o).le

end OAI.NumberTheory.Langlands.Law.Optim

/-! ## Classic optimum with literal battery sides -/

namespace OAI.NumberTheory.Langlands.Law.Optim

open scoped Ac
variable {C A : Ac.{0}}

private theorem conjugate (Z : AF (Edge C) A) {F G : AF C A}
    (i : AI F (run Z).left) (k : AI G (run Z).right) :
    ∃ t : AT F G, Nonempty (AI (track t) Z) := by
  let t := i.hom.seq ((run Z).wire.seq k.inv)
  refine ⟨t, ⟨Collage.glueIso (track t) Z i k ?_⟩⟩
  intro x
  change ((i.app x).hom ≫ₐ (run Z).wire.app x ≫ₐ (k.app x).inv) ≫ₐ (k.app x).hom = _
  rw [Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]
  rfl

variable [Tensor A] [Abel A] [Measured A] [TensorMeasured A]

private theorem both (Z : AF (Edge C) A) {F G : AF C A}
    (m : BatteryIso F (run Z).left) (n : BatteryIso G (run Z).right) :
    ∃ (W : A) (t : AT (amp F W) (amp G W)), len A W = 1 ∧
      Nonempty (AI (track t) (amp Z W)) := by
  obtain ⟨U,u,m⟩ := m
  obtain ⟨V,v,n⟩ := n
  obtain ⟨i⟩ := m.fits (.left U V)
  obtain ⟨k⟩ := n.fits (.right U V)
  obtain ⟨t,h⟩ := conjugate (amp Z _) i k
  exact ⟨_,t,by rw [len_tObj,u,v,mul_one],h⟩

variable [Serre.Available.{0}]
  {I : Type} {U : UFrame I} {F : AF C (Step U A)} {M : AF C A}

private theorem carry (h : BatteryIso (M.seq (U.rankedDiag A)) F)
    {J : Type} {V : UFrame J} (r : V.Reindex U) :
    BatteryIso (M.seq (V.rankedDiag A)) (F.seq (r.ranked _)) := by
  rw [← r.rankedDiag_seq A]
  exact h.post (r.rankedT _) (r.ranked_scales _)

private theorem align [ComparisonAPI] [QLinear A] [AllLengths A]
    (hs : HasSeed A) (h : Descends (own M) F) :
    ∃ (J : Type) (V : UFrame J) (r : V.Reindex U),
      BatteryIso (M.seq (V.rankedDiag A)) (F.seq (r.ranked _)) := by
  obtain ⟨_,V,r,k⟩ := Descends.compare hs (descends_diag U M) h
  exact ⟨_,V,r, by rw [← r.rankedDiag_seq]; exact k⟩

public theorem proveClassic [Hub.API] [ComparisonAPI] :
    ClassicAPI := by
  constructor
  intro C A _ _ _ _ _ _ hs M N
  obtain ⟨_,_,Z,h⟩ := restrict_peak hs M N
  obtain ⟨_,_,r,l⟩ := align hs h.descends_left
  obtain ⟨_,V,s,k⟩ := align hs (h.reindex r).descends_right
  have g : Crown M N _ := (h.reindex r).reindex s
  obtain ⟨W,t,w,⟨e⟩⟩ := both ((Z.seq (r.ranked _)).seq (s.ranked _)) (carry l s) k
  exact ⟨_,V,W,t,w, g.transfer (Descends.iso (Descends.amp g.desc w) e.symm)⟩

end OAI.NumberTheory.Langlands.Law.Optim
