module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.IntegralSplitting
public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Tangents

/-!
# Integral models of rigidification groups

We can work with Noetherian base, given an integral tangent
basis of the second group. Replay the rigidification torsor
construction in this setting; it's enough to keep track of
coordinates on basis vectors. The models do restrict to the
previous rigidification groups in the generic fiber.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

open DualNumber Depot

variable {O R T : Type} [CommRing O] [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
  {X Y : AGp (Sp O)} {ι : Type} {s : (Sp O).pt R} {t : (Sp O).pt T}

namespace Warp

variable (B : Biext X Y) (P : Staff Y ι)

/-- Transition shifts, tested on the basis. -/
def shift (φ : R →+* T) (x : X.pt s) (i : ι) :=
  Ink.tick (gap B.L (mapCoeff φ) (X.liftDual s x) (P.b s i).dualPt)

/-- Shift in the addition law. -/
def sway (x x' : X.pt s) (i : ι) :=
  Ink.tick (B.l (X.liftDual s x) (X.liftDual s x') (P.b s i).dualPt)

omit [IsLocalRing R] [IsLocalRing T] in
lemma mapLift (φ : R →+* T) (h : s.map φ = t) (x : X.pt s) :
    X.map (mapCoeff φ) (thick_map φ h) (X.liftDual s x) = X.liftDual t (X.map φ h x) := by
  simp [liftDual, map_map, mapCoeff_comp_algebraMap]

lemma mapProbe (φ : R →+* T) (h : s.map φ = t) (i) :
    Y.map (mapCoeff φ) (thick_map φ h) (P.b s i).dualPt = (P.b t i).dualPt := by
  rw [← dualPt_lieMap φ h,P.natural]

lemma shift_seq {A : Type} [CommRing A] [IsLocalRing A] (φ : R →+* T) (h : s.map φ = t)
    (ψ : T →+* A) (x : X.pt s) (i) :
    shift B P (ψ.comp φ) x i = shift B P ψ (X.map φ h x) i + ψ (shift B P φ x i) := by
  unfold shift
  rw [show mapCoeff (ψ.comp φ) = (mapCoeff ψ).comp (mapCoeff φ) from rfl,
      gap_seq _ _ (thick_map φ h),mapLift φ h,mapProbe P φ h,map_add,Ink.tick_map]

lemma sway_move (φ : R →+* T) (h : s.map φ = t) (x x' : X.pt s) (i) :
    sway B P (X.map φ h x) (X.map φ h x') i =
      shift B P φ (x+x') i - shift B P φ x i - shift B P φ x' i + φ (sway B P x x' i) := by
  unfold sway shift
  rw [← mapLift,← mapLift,← mapProbe P φ h,B.move_l]
  simp

lemma shift_local (φ : R →+* T) [IsLocalHom φ] (x : X.pt s) (i) :
    shift B P φ x i = 0 := by
  have : IsLocalHom (mapCoeff φ) :=
    ⟨fun _ h => IsLocalHom.map_nonunit (f := red R) _
      (IsLocalHom.map_nonunit (f := φ) _ (h.map (red T)))⟩
  simp [shift]

lemma sway_zero (x : X.pt s) (i) : sway B P 0 x i = 0 := by simp [sway]

def spot (x : X.pt s) (i : ι) :=
  (pairPt (X.liftDual s x) (P.b s i).dualPt).val

lemma spot_support (x : X.pt s) (i) :
    (spot P x i).support = (inl X Y).alg.hom x.val.support := by
  have e := thick_red s
  rw [← Scheme.pt.support_pt,alg_val,← Scheme.pt.support_map (spot P x i) (red R),
      spot,← val_map _ e,map_pairPt]
  rw [← redDual,← redDual]
  simp

def shade (u : (X.prod Y).alg.X.Rawˣ) (x : X.pt s) (i : ι) :=
  Ink.tick (Ink.fromU ((spot P x i).evalU u))

lemma shade_move (φ : R →+* T) (h : s.map φ = t) (x : X.pt s)
    (u : (X.prod Y).alg.X.Rawˣ)
    (hu : B.L.RegAt ((inl X Y).alg.hom x.val.support) u.val) (i) :
    shade P u (X.map φ h x) i = shift B P φ x i + φ (shade P u x i) := by
  have e : (spot P x i).map (mapCoeff φ) = spot P (X.map φ h x) i := by
    rw [spot,← val_map _ (thick_map φ h),map_pairPt,mapLift φ h,mapProbe P φ h]; rfl
  unfold shade shift
  rw [← e,LineBundle.evalU_travel _ _ (by rw [spot_support]; exact hu),
      Ink.fromU_mul,map_add, ← Ink.tick_map]
  rfl

variable [Finite ι]

local notation "H" => stdVector (Sp O) ι
local notation "vec" => (stdVectorCoords (Sp O) ι)

def code : (H).Code X.alg where
  val φ _ x := ((vec).pt _).symm (shift B P φ ((X.rawEquiv _).symm x))
  cocycle φ h ψ k x := by
    obtain ⟨x,rfl⟩ := (X.rawEquiv _).surjective x
    apply ((vec).pt _).injective
    funext i
    simp only [map_add, Pi.add_apply,(vec).naturality,AddEquiv.apply_symm_apply,
      transferPt_rawEquiv, Equiv.symm_apply_apply]
    exact shift_seq B P φ h ψ x i

lemma code_val (φ : R →+* T) (h : s.map φ = t) (x) :
    (vec).pt t ((code B P).val φ h x) = shift B P φ ((X.rawEquiv s).symm x) :=
  AddEquiv.apply_symm_apply ..

lemma zlt [IsLocallyNoetherian (Sp O)] : (code B P).ZLT := by
  intro x
  obtain ⟨u,hu⟩ := B.L.exists_frame' ((inl X Y).alg.hom x)
  obtain ⟨W,hx,hw⟩ := hu.exists_regOn
  let U := (inl X Y).alg.hom ⁻¹ᵁ W
  let j := X.alg.openImm U
  let r : (H).Cochain (X.alg.openSub U) :=
    ⟨fun x => ((vec).pt _).symm (shade P u (X.run j x))⟩
  refine ⟨U,hx,r,(r.d_eq _).mpr ?_⟩
  intro R T _ _ _ _ s t φ h z
  apply ((vec).pt t).injective
  funext i
  simp only [r,map_add,Pi.add_apply,(vec).naturality,AddEquiv.apply_symm_apply,
    Code.pull_val,code_val,run_transferPt]
  apply shade_move B P φ h
  apply hw
  show (j.hom.pt z.val).support ∈ U
  rw [Scheme.pt.support_pt]
  exact z.val.support.property

end Warp
open Warp

structure Twill (B : Biext X Y) (P : Staff Y ι) where
  G : AGp (Sp O)
  p : G ⟶ X
  note {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp O).pt R} : G.pt s → ι → R
  move {R T : Type} [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
    {s : (Sp O).pt R} {t : (Sp O).pt T} (φ : R →+* T) (h : s.map φ = t) (x) (i) :
    note (G.map φ h x) i = shift B P φ (p.pt s x) i + φ (note x i)
  note_add {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp O).pt R} (x y) (i) :
    note (x+y) i = sway B P (p.pt s x) (p.pt s y) i + note x i + note y i
  bij {R : Type} [CommRing R] [IsLocalRing R] (s : (Sp O).pt R) :
    Function.Bijective (fun x => (p.pt s x,note x))

namespace Twill

lemma nonempty [Finite ι] [IsLocallyNoetherian (Sp O)]
    (B : Biext X Y) (P : Staff Y ι) : Nonempty (Twill B P) := by
  let v := stdVectorCoords (Sp O) ι
  obtain ⟨G,j,p,r,m⟩ := makeExt (zlt B P)
    (fun x y => (v.pt _).symm (sway B P x y))
    (by
      intro R T _ _ _ _ s t φ h x y
      apply (v.pt t).injective
      funext i
      simp only [v,map_add,map_sub,Pi.add_apply,Pi.sub_apply,VectorCoords.naturality,
        AddEquiv.apply_symm_apply,code_val,Equiv.symm_apply_apply]
      exact sway_move ..)
    (by intros; congr 1; funext; rw [sway,sway,B.comm_l])
    (by
      intros; rw [← map_add,← map_add]; congr 1; funext
      simp only [Pi.add_apply,sway,map_add (X.liftDual _),← map_add Ink.tick,B.assoc_l])
  refine ⟨⟨G,p,fun x => v.pt _ (r.val x),?_,?_,?_⟩⟩
  · intros
    simp only [r.val_map,v,map_add,Pi.add_apply,VectorCoords.naturality,code_val,Equiv.symm_apply_apply]
  · intros; simp [m]
  · intro R _ _ s
    refine ⟨fun _ _ h => r.ext_pt (congrArg Prod.fst h) ((v.pt s).injective (congrArg Prod.snd h)),?_⟩
    rintro ⟨x,n⟩
    exact ⟨r.pt x ((v.pt s).symm n),by simp⟩

variable {B : Biext X Y} {P : Staff Y ι}
  (V : Twill B P)

def pt (x : X.pt s) (n : ι → R) := ((V.bij s).surjective (x,n)).choose

@[simp] lemma p_pt (x : X.pt s) (n) : V.p.pt s (V.pt x n) = x :=
  congrArg Prod.fst ((V.bij s).surjective (x,n)).choose_spec

@[simp] lemma note_pt (x : X.pt s) (n) : V.note (V.pt x n) = n :=
  congrArg Prod.snd ((V.bij s).surjective (x,n)).choose_spec

lemma ext_pt {x y : V.G.pt s} (e : V.p.pt s x = V.p.pt s y)
    (h : ∀ i, V.note x i = V.note y i) : x = y :=
  (V.bij s).injective (Prod.ext e (funext h))

lemma note_local (φ : R →+* T) [IsLocalHom φ] (h : s.map φ = t) (x) (i) :
    V.note (V.G.map φ h x) i = φ (V.note x i) := by rw [move,shift_local,zero_add]

@[simp] lemma note_zero (i) : V.note (0 : V.G.pt s) i = 0 := by
  simpa [sway_zero] using (V.note_add (0 : V.G.pt s) 0 i).symm

lemma smooth [IsLocallyNoetherian (Sp O)] [Smooth X.alg.π] : Smooth V.G.alg.π := by
  refine Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun a => Scheme.Hom.coord_empty.mp
    (Scheme.Hom.Coord.of_lift Empty.elim (V.G.alg.π.fpAt _) ?_)
  intro T R _ _ _ _ φ _ h nil s y _ e _ _
  let z : V.G.pt (s.map φ) := ⟨y,e.symm⟩
  let x := V.p.pt _ z
  obtain ⟨x',hx',hx⟩ := (X.alg.π.smoothAt _).lift h ⟨2,nil⟩ rfl x.property.symm
  choose n hn using fun i => h (V.note z i)
  let w := V.pt ⟨x',hx⟩ n
  refine ⟨w.val,?_,w.property,fun i => i.elim⟩
  have l : V.G.map φ rfl w = z :=
    V.ext_pt (by
      erw [V.p.naturality, p_pt]
      exact AGp.pt.ext ((val_map ..).trans hx')) (fun i => by erw [note_local, note_pt, hn])
  exact (val_map ..).symm.trans (congrArg AGp.pt.val l)

variable {O' : Type} [CommRing O'] {u : Sp O ⟶ Sp O'} {X' Y' : AGp (Sp O')}
  (α : Cart u X X') (β : Cart u Y Y') {P' : Staff Y' ι} {C : Biext X' Y'}
  {s' : (Sp O').pt R}

lemma shift_base (e : u.pt s = s') (φ : R →+* T) (x) (i) :
    shift (C.base α β) (P'.pull β) φ x i = shift C P' φ (α.pt e x) i := by
  unfold shift
  rw [Biext.base_L, ← α.pt_liftDual e, ← P'.pull_b β e i, β.dualPt_d,
      ← gap_carry]

lemma sway_base (e : u.pt s = s') (x x') (i) :
    sway (C.base α β) (P'.pull β) x x' i = sway C P' (α.pt e x) (α.pt e x') i := by
  unfold sway
  rw [← α.pt_liftDual e, ← α.pt_liftDual e, ← P'.pull_b β e i, β.dualPt_d,
      ← Biext.base_l]

variable (W : Twill C P')

structure Under (W : Twill C P') (α : Cart u X X') (c : Cart u V.G W.G) : Prop where
  comm : c.Comm α V.p W.p
  note {R : Type} [CommRing R] [IsLocalRing R]
    {s : (Sp O).pt R} {s' : (Sp O').pt R} (e : u.pt s = s') (z) :
    W.note (c.pt e z) = V.note z

lemma exists_under [IsLocallyNoetherian (Sp O)]
    (hB : B = C.base α β) (hP : P = P'.pull β) :
    ∃ c, V.Under W α c := by
  subst B P
  refine (makeCart
    (fun z => W.pt (α.pt rfl (V.p.pt _ z)) (V.note z)) ?_ ?_ ?_).imp (fun _ hc =>
      ⟨commLocal (by intros; simp [hc]), by rintro _ _ _ s _ rfl; simp [hc]⟩)
  · intro R T _ _ _ _ s t φ h z
    apply W.ext_pt (by simp [α.pt_map rfl rfl φ h (along u φ h)])
    simp [move,shift_base _ _ rfl]
  · intro R _ _ s x y
    apply W.ext_pt (by simp)
    simp [note_add,sway_base _ _ rfl]
  · intro R _ _ s
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun z => V.pt ((α.pt rfl).symm (W.p.pt _ z)) (W.note z),
        fun _ => V.ext_pt (by simp) (by simp),
        fun _ => W.ext_pt (by simp) (by simp)⟩

end Twill

def Rig.twill {K : Type} [Field K] {X Y : AGp (Sp K)} {B : Biext X Y}
    (V : Rig B) (P : Staff Y ι) : Twill B P where
  G := V.G
  p := V.p
  note x i := V.note x (P.b _ i)
  move φ h x i := by rw [← P.natural φ h,V.note_map]; rfl
  note_add x y i := by rw [V.note_add,LinearMap.add_apply,LinearMap.add_apply,B.d_apply]; rfl
  bij := by
    intro R _ _ s
    refine ⟨fun _ _ e => V.ext_pt (congrArg Prod.fst e)
      ((P.b s).ext (congrFun (congrArg Prod.snd e))),?_⟩
    rintro ⟨x,n⟩
    exact ⟨V.pt x ((P.b s).constr R n),by simp⟩

open Jar
namespace Twill

variable {B : Biext X Y} {P : Staff Y ι} {a b c : Jar (Sp O)}
  (V : Twill B P) (M : Cloth B a)

def pitch (f : a ⟶ b) (x : Bulb X b) (v : Y.Lie b.s) : b :=
  Ink.tick (M.val (f ≫ b.up) (relay X b.up x) (bud Y b v))

lemma pitch_move (f : a ⟶ b) (e : b ⟶ c) (x v) :
    pitch M (f ≫ e) (relay X e x) (Y.lieMap e.val e.along v) = e.val (pitch M f x v) := by
  unfold pitch
  rw [Category.assoc,← relay_comp,← up_dPour e,relay_comp,
    ← Category.assoc, bud_lieMap,M.moves]
  exact Ink.tick_map ..

def notch (f : a ⟶ b) (x : Bulb X b) : V.G.pt b.s :=
  V.pt x.val (fun i => pitch M f x (P.b _ i))

lemma notch_move (f : a ⟶ b) (e : b ⟶ c) (x) :
    pour V.G e (V.notch M f x) = V.notch M (f ≫ e) (relay X e x) := by
  unfold pour notch
  refine V.ext_pt (by simp; rfl) (fun i => ?_)
  rw [note_local,note_pt,note_pt,← pitch_move,P.natural]

lemma notch_add (f : a ⟶ b) (x x') :
    V.notch M f (x+x') = V.notch M f x + V.notch M f x' := by
  unfold notch
  refine V.ext_pt (by simp) (fun i => ?_)
  rw [note_add,note_pt,note_pt,note_pt,p_pt,p_pt]
  unfold pitch
  rw [map_add,M.left,map_add,map_add]
  rfl

lemma notch_zero (f : a ⟶ b) : V.notch M f 0 = 0 := by simpa using (V.notch_add M f 0 0).symm

def mark : Glyph a X V.G where
  send {b} f x := ⟨V.notch M f x, show pour V.G b.tip _ = 0 by
    rw [notch_move,(bleach_tip _).relay_zero,notch_zero]⟩
  moves _ _ _ := Subtype.ext (V.notch_move ..)

lemma adds_mark : (V.mark M).Adds := fun _ _ _ _ => Subtype.ext (V.notch_add ..)

lemma mark_section (f : a ⟶ b) (x) : lamp V.p b ((V.mark M).send f x) = x :=
  Subtype.ext (V.p_pt ..)

lemma mark_note (f : a ⟶ b) (x) (i) :
    V.note ((V.mark M).send f x).val i = pitch M f x (P.b _ i) :=
  congrFun (V.note_pt ..) i

/-- Transported frame. -/
def film (f : a ⟶ b) (φ : b.R →+* R) (x : Bulb X b) (y : Bulb Y b) :=
  gap B.L φ x.val y.val + Ink.map φ (M.val f x y)

lemma mark_film (f : a ⟶ b) (φ : b.R →+* R) (e : b.s.map φ = s) (x) (i) :
    V.note (V.G.map φ e ((V.mark M).send f x).val) i =
      Ink.tick (film M (f ≫ b.up) (mapCoeff φ) (relay X b.up x) (bud Y b (P.b _ i))) := by
  have h : V.p.pt b.s ((V.mark M).send f x).val = x.val := V.p_pt ..
  rw [V.move,V.mark_note,h,
      film,map_add]
  rw [Ink.tick_map]; rfl

lemma film_dew (N : DewCloth B) (f : a ⟶ b) (φ : b.R →+* R) (e : b.s.map φ = s)
    (x y) (hx : Dew x.val) (hy : Dew y.val) :
    film (N.cloth a) f φ x y = N.val _ _ (hx.map φ e) (hy.map φ e) :=
  (N.move φ e _ _ hx hy).trans (by rw [← N.eval_nil]; rfl) |>.symm

lemma film_local (f : a ⟶ b) (φ : b.R →+* R) [IsLocalHom φ] (x y) :
    film M f φ x y = Ink.map φ (M.val f x y) := by simp [film]

lemma film_relay (f : a ⟶ b) (g : b ⟶ c) (φ : c.R →+* R) (x y) :
    film M (f ≫ g) φ (relay X g x) (relay Y g y) = film M f (φ.comp g.val) x y := by
  unfold film
  rw [M.moves,gap_seq _ _ g.along,gap_local _ g.val,map_zero,add_zero]
  rfl

end Twill
end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
