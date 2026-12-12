module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Endpoints
public import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkIsBeacon
import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Arcs
import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.CoefficientFields

/-!
# A ticket to the orchard

Port of aspects of `One/M/Mono/{Ticket,Machine}`.

Good anchors for a chosen curve; entry into the fiber cube;
proof of the detaching property (PL readers separate).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open MumfordTate.M hiding Farm

variable {k₀ : Type} [Field k₀] {ζ : k₀ →+* ℂ}

namespace Orchard

open CategoryTheory AlgebraicGeometry Polynomial
open Betti Cell Curves

variable {F : Farm ζ} {G : Orchard F}

/-! ## Ordinary curve -/

namespace Curve

variable (B : G.Curve)

abbrev scene : Scene F.n F.r k₀ := ofLine B.C B.beacon
abbrev param := ordBase B.C.toLineGeometry

abbrev plane := B.scene.plane ζ
abbrev base := B.param.An (Sp.pt ζ)

abbrev o := B.C.ordAff

abbrev ordCart : SFT.CartNat B.o B.C.ordinary B.scene.F :=
  B.C.ordinaryCart.factor (B.C.chartCart B.C.aff) _ B.C.ordAff_inc

def panel : Cube.Panel B.C.ordinary :=
  (Cube.exists_panel (X := B.C.ordinary) (fun _ => B.cube.closed _)).some

abbrev frame : G.Frame B.param B.C.ordinary := ⟨B.slice,B.cube,B.panel⟩

lemma plane_lift (z : B.plane) :
    ∃ x : B.base, B.o.pt x.val = point ζ z := by
  obtain ⟨x,hx⟩ := Cultivation.lift_ordAff_pt (L := B.C.toLineGeometry) (point ζ z) (by
    rw [point, Sp.toRingHom_pt]
    exact B.scene.on_plane z)
  refine ⟨⟨x,?_⟩,hx⟩
  rw [param,ordBase, Scheme.pt.pt_comp, hx]
  simp [point, Sp.map_pt]

def lift : C(B.plane,B.base) where
  toFun z := (B.plane_lift z).choose
  continuous_toFun := by
    rw [Topology.IsEmbedding.subtypeVal.continuous_iff,
      B.o.isOpenEmbedding_pt.isEmbedding.continuous_iff]
    exact (continuous_point ζ |>.comp continuous_subtype_val).congr
      (fun z => (B.plane_lift z).choose_spec.symm)

lemma lift_eq (z : B.plane) :
    B.o.pt (B.lift z).val = point ζ z :=
  (B.plane_lift z).choose_spec

abbrev az (x : B.base) : ℂ := (B.o.pt x.val).toRingHom X

lemma az_eq (x : B.base) :
    point ζ (B.az x) = B.o.pt x.val :=
  letI : Oriole k₀ := ⟨ζ⟩
  (OrderedWords.point_az B.o x).symm

lemma az_mem (x : B.base) : B.az x ∈ B.plane := by
    rw [B.scene.mem_plane]
    have unit : IsUnit (algebraMap k₀[X] B.C.line.R B.scene.d) :=
      IsLocalization.Away.algebraMap_isUnit ..
    have : IsUnit ((point ζ (B.az x)).toRingHom B.scene.d) := by
      rw [az_eq, o, LineGeometry.ordAff_def, Sp.map_pt, Sp.toRingHom_pt]
      exact unit.map x.val.toRingHom
    rw [point, Sp.toRingHom_pt] at this
    exact this.ne_zero

def drop : C(B.base,B.plane) :=
  ⟨_, (Sp.continuous_toRingHom (B.o.continuous_pt.comp continuous_subtype_val) X).subtype_mk
    B.az_mem⟩

lemma lift_drop (x : B.base) : B.lift (B.drop x) = x :=
  Subtype.ext (B.o.isOpenEmbedding_pt.injective ((B.lift_eq _).trans (B.az_eq x)))

abbrev g := B.slice.g.comp B.lift

lemma cap {n : ℕ} {x : G.good} {γ : Fin n → πpath x x}
    (h : Captures B.slice.g γ) : Captures B.g γ :=
  h.of_factor _ B.drop (fun _ => congrArg B.slice.g (B.lift_drop _))

lemma over_place {a : k₀} {z : B.plane} (h : ζ a = (z : ℂ)) :
    ∃ p : Sp k₀ ⟶ Sp B.C.line.R, p ≫ B.o = Sp.map (evalRingHom a) := by
  have hu : IsUnit (evalRingHom a B.scene.d) := by
    rw [isUnit_iff_ne_zero]
    have hu : (ζ.comp (evalRingHom a)) B.scene.d ≠ 0 := by
      rw [show ζ.comp (evalRingHom a) = eval₂RingHom ζ z from
        ringHom_ext (by simp) (by simpa using h)]
      exact B.scene.on_plane z
    exact fun e => hu (by rw [RingHom.comp_apply,e,map_zero])
  exact ⟨Sp.map (IsLocalization.Away.lift _ hu), by
    rw [o, LineGeometry.ordAff_def, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext <| IsLocalization.Away.lift_eq _ hu)⟩

end Curve

structure Ticket (B : G.Curve) where
  a : k₀
  z : B.plane
  here : ζ a = z

namespace Ticket

variable {B : G.Curve} (T : Ticket B)

abbrev place := (B.over_place T.here).choose
lemma enter : T.place ≫ B.o = Sp.map (evalRingHom T.a) := (B.over_place T.here).choose_spec

lemma home : T.place ≫ B.param = 𝟙 _ := by
  change T.place ≫ B.o ≫ _ = _
  rw [← Category.assoc, T.enter, ← Sp.map_comp,
    show (evalRingHom T.a).comp C = .id _ from RingHom.ext (fun _ => eval_C), Sp.map_id]

lemma visit :
    (Sp.map (evalRingHom T.a)).pt (Sp.pt ζ) = point ζ T.z := by rw [point_eval, T.here]

lemma atLift : T.place.pt (Sp.pt ζ) = (B.lift T.z).val :=
  B.o.isOpenEmbedding_pt.injective (by
    rw [← Scheme.pt.pt_comp,T.enter,T.visit,B.lift_eq])

abbrev K := B.C.ordinary ⋙ SFT.baseChangeFunctor T.place
abbrev kCart : SFT.CartNat T.place T.K B.C.ordinary := SFT.cartNat _ _

def station : Station T.K (B.g T.z) where
  frame := B.frame.bc T.kCart T.home
  eqn := B.frame.g_bc T.home (s := mainPt ζ) T.atLift

abbrev cart : SFT.CartNat (Sp.map (evalRingHom T.a)) T.K B.scene.F :=
  (T.kCart.comp B.ordCart).cast T.enter

abbrev along := Cube.along T.cart

abbrev cell := Cube.cell T.K

abbrev HB (R : Type) [AddCommGroup R] := T.cell.HB (Sp.pt ζ) R F.r

variable (R : Type) [CommRing R]

abbrev inr : B.scene.B ζ T.z R ≃ₗ[R] T.HB R :=
  (Cube.isCart_along T.cart).pullBEquiv R F.r T.visit

lemma inr_eq (x) :
    T.inr R x = pullB _ R F.r T.along.hom (B.scene.atFiber ζ T.a T.here R x) :=
  T.along.pullB_fac ..

lemma inr_eq' (x) :
    T.inr R x = (Cube.along T.kCart).pullB R F.r T.atLift
      ((Cube.along B.ordCart).pullB R F.r (B.lift_eq T.z) x) := by
  change (Cube.along T.cart).pullB R F.r T.visit x = _
  rw [cart,Cube.along_cast,Cube.along_comp,
    Cell.Along.pullB_cast _ _ (Cell.Along.pt_comp' T.atLift (B.lift_eq T.z) rfl)]
  exact Cell.Along.pullB_comp _ _ T.atLift (B.lift_eq T.z) _ _ _

lemma cast_inr (L : Type) [CommRing L] [Algebra R L] (x) :
    T.cell.castB (Sp.pt ζ) F.r R L (T.inr R x) =
      T.inr L (B.scene.coeff ζ T.z R L x) := by
  rw [Cell.castB_apply, Scene.coeff, Cell.castB_apply]
  exact T.along.postS_pullB ..

lemma bright_inr (x) (h : Bright x) : Bright (T.inr ℤ x) :=
  (bright_pullB T.cart T.visit x).mpr h

abbrev Loop := πpath T.z T.z

abbrev move (p : T.Loop) := G.packet.tr R F.d (p.map B.g)

abbrev Sharp : Prop := SharpVariation (T.move ℚ)

variable [StiffGeometry]

def walk (p : T.Loop) : T.HB R ≃ₗ[R] T.HB R :=
  (T.inr R).symm.trans ((B.scene.tr ζ R p).trans (T.inr R))

lemma walk_inr (p : T.Loop) (x) :
    T.walk R p (T.inr R x) = T.inr R (B.scene.tr ζ R p x) := by simp [walk]

abbrev step : C(B.plane,(Sp B.C.line.R).pt ℂ) :=
  ⟨fun z => (B.lift z).val, continuous_subtype_val.comp B.lift.continuous⟩

lemma stiff :
    (Cube.cell B.C.ordinary).Stiff (SFT.anOver _) (step (B := B)) := by
  apply Cell.stiff_of_smooth
  · intro i
    have : IsProjective ((Cube.cell B.C.ordinary).X i).π := B.C.projective_ordinary i
    exact IsProjective.isProper _
  · exact B.C.smooth_ordinary

abbrev land := (Cube.along T.kCart).pullB R F.r T.atLift

lemma walk_land (p : T.Loop) (x) :
    T.walk R p (T.land R x) = T.land R (stiff.tr R F.r p x) := by
  obtain ⟨y,rfl⟩ := ((Cube.isCart_along B.ordCart).bijective_pullB R F.r (B.lift_eq T.z)).2 x
  rw [land, ← T.inr_eq', walk_inr, T.inr_eq']
  exact congrArg (T.land R)
    ((Cube.along B.ordCart).pullB_tr R F.r stiff (B.scene.stiff ζ) B.lift_eq p y)

omit [StiffGeometry] in
lemma land_code (x) :
    T.land R (B.frame.code (t := B.lift T.z) (a := B.g T.z) rfl R F.r x) =
      T.station.frame.code T.station.eqn R F.r x :=
  B.frame.pullB_code rfl R F.r T.kCart T.home (s := mainPt ζ) T.atLift x

lemma walk_code (p : Path T.z T.z) (x) :
    T.walk R (.mk p) (T.station.frame.code T.station.eqn R F.r x) =
      T.station.frame.code T.station.eqn R F.r
        (subPull R _ (route_outer (p.map B.g.continuous)) _ x) := by
  rw [← land_code,← land_code,walk_land]
  obtain ⟨y,h,h'⟩ := B.frame.horizontal R F.r (B.lift.comp p.toContinuousMap)
    (p.map B.g.continuous) (fun _ => rfl) (t := B.lift T.z) (t' := B.lift T.z) rfl rfl
    (congrArg (step (B := B)) p.source) (congrArg (step (B := B)) p.target) x
  rw [← h, ← h']
  exact congrArg (T.land R) (stiff.trPath_path R F.r p y)

end Ticket

namespace Ticket

variable {B : G.Curve} (T : Ticket B)
variable [Cube.BettiPair] [StiffGeometry] [AnRegular] [Poincare]
    {R : Type} [Field R]

abbrev reader (d : G.Dial R) :
    Reader R (T.HB R) (G.Van R (B.g T.z)) (G.Env R) :=
  T.station.reader d

lemma relay (d : G.Dial R) (γ : T.Loop) :
    (T.reader d).Symmetry 1 (T.walk R γ) (T.move R γ) .id := by
  unfold Loop πpath at γ
  induction γ with
  | mk p =>
    have w v : (T.walk R (.mk p)).toLinearMap (T.station.encode R v) =
        T.station.encode R (subPull R _ (route_outer (p.map B.g.continuous)) _ v) :=
      T.walk_code R p v
    refine ⟨one_ne_zero,(T.move R _).surjective,?_,?_,?_⟩
    · intro c e
      obtain ⟨u,rfl⟩ := (T.station.encode R).surjective c
      rw [w,one_mul,reader,Station.R_encode,Station.R_encode]
      exact d.pair_route T.station.regular T.station.regular _ _ _
    · intro c
      obtain ⟨u,rfl⟩ := (T.station.encode R).surjective c
      rw [w,reader,Station.W_encode,Station.W_encode]
      exact G.send_route ..
    · exact fun e => G.packet.π_tr ..

lemma separate (d : G.Dial ℚ) (sharp : T.Sharp) (hr : RichRestriction)
    (c : T.HB ℚ) (h : (T.reader d).W c ≠ 0) (e)
    (he : ∀ γ : T.Loop, (T.reader d).R (T.walk ℚ γ c) e = 0) :
    e = 0 := by
  refine (T.reader d).separate (T.station.reader_exact G.host hr d) (T.walk ℚ) ?_
    (T.move ℚ) sharp (fun γ _ _ => ((T.relay d γ).pair ..).trans (one_mul _))
    (fun γ => (T.relay d γ).write)
    c h e he
  intro p q
  refine ⟨q.trans p.symm, fun x => ?_⟩
  simp [walk]
  let y := (B.scene.tr ζ ℚ q) ((T.inr ℚ).symm x)
  change (B.scene.tr ζ ℚ p) ((T.inr ℚ).symm ((T.inr ℚ) ((B.scene.tr ζ ℚ p).symm y))) = y
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

end Ticket

open Path.Homotopic.Quotient in
private lemma passSharp {X B S ι : Type} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace S] [PathConnectedSpace S] (V : VanPacket X B)
    (n : ℤ) (g : C(S,V.good)) (a : S)
    {x : V.good} {γ : ι → πpath x x}
    (hγ : SharpVariation (V.tr ℚ n ∘ γ)) (cap : Captures g γ) :
    SharpVariation (fun q : πpath a a => V.tr ℚ n (q.map g)) := by
  obtain ⟨b,r,h⟩ := cap
  let l : πpath a b := .mk (PathConnectedSpace.somePath ..)
  apply hγ.transport _ (V.tr ℚ n ((l.map g).trans r.symm))
  intro i
  obtain ⟨q,hq⟩ := h i
  refine ⟨l.trans (q.trans l.symm), fun y => ?_⟩
  apply (V.tr ℚ n r).injective
  rw [Function.comp_apply, ← V.tr_trans_apply ℚ n (γ i), ← hq]
  simp

open Filter Topology

lemma tendsto_rat : Tendsto (fun a : ℚ => (a : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have c : Continuous (fun a : ℚ => (a : ℂ)) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.comp Rat.continuous_coe_real
  simpa using c.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto

variable [StiffGeometry] [CharZero k₀]

def Ticket.Marked {B : G.Curve} (T : Ticket B) : Prop :=
  ∃ c, B.scene.FromCusp ζ T.z c ∧ Bright c

lemma tickets (surv : SurvivalK) (B : G.Curve) :
    ∀ᶠ a : ℚ in 𝓝[>] 0, ∃ T : Ticket B, T.a = a ∧ T.Marked := by
  obtain ⟨ε,hp,h⟩ := surv ζ B.scene _ F.projective B.witness
  set Z := (B.scene.poles ζ : Set ℂ) \ {0}
  have hZ : Zᶜ ∈ 𝓝 0 :=
    (B.scene.poles ζ).finite_toSet.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [self_mem_nhdsWithin, tendsto_rat hZ, tendsto_rat (Metric.closedBall_mem_nhds _ hp)]
    with a ha hm hb
  have nz : (a : ℂ) ≠ 0 := by exact_mod_cast (show 0 < a from ha).ne'
  let z : B.plane := ⟨a, fun he => hm ⟨he,nz⟩⟩
  change (a : ℂ) ∈ Metric.closedBall 0 ε at hb
  exact ⟨⟨a,z,map_ratCast ζ a⟩,rfl,h z (by simpa [z] using hb)⟩

lemma sharpTickets [HBFinite] (surv : SurvivalK) (curves : G.HasCurves)
    (live : Odd F.d) :
    ∃ B : G.Curve, 2 ≤ B.scene.d.natDegree ∧
      ∀ᶠ a : ℚ in 𝓝[>] 0, ∃ T : Ticket B, T.a = a ∧ T.Marked ∧ T.Sharp := by
  obtain ⟨B,-⟩ := curves (x := G.path_good.nonempty.to_subtype.some)
    (n := 0) (fun _ => .refl _)
  obtain ⟨_,T,-⟩ := (tickets surv B).exists
  have := T.station.finite G.host
  obtain ⟨n,γ,hγ⟩ := (G.sharpPencil.sharp (.inl live) (B.g T.z)).finite
  obtain ⟨A,big,h⟩ := curves γ
  refine ⟨A,big,?_⟩
  filter_upwards [tickets surv A] with a ha
  obtain ⟨U,u,m⟩ := ha
  exact ⟨U,u,m,passSharp G.packet F.d A.g U.z hγ (A.cap h)⟩

end Orchard

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
