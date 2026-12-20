module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Frame
public import OAI.NumberTheory.Transcendence.MixedTate.AV.JetExtension
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exact
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineMult

/-!
# Frame derivatives

Ink.tick evaluates logarithmic derivative on a dual number.
Slant is a pairing of maps adjoint with respect to biextensions.
We take derivatives in the right variable of frame changes,
including the shifts of frame under base change. At (x,0) these
derivatives describe a torsor of rigidifications.

Also some general infrastructure to help represent extension laws.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

open DualNumber

variable {R S : Type} [CommRing R] [CommRing S]

namespace Ink

def raw (a : Ink R[ε]) : R := (-a).val.fst * a.val.snd

private lemma raw_eq (a : Ink R[ε]) : raw a * a.val.fst = a.val.snd := by
  rw [raw,mul_right_comm, ← TrivSqZeroExt.fst_mul, ← val_add, neg_add_cancel,
    val_zero,TrivSqZeroExt.fst_one,one_mul]

/-- Evaluate log derivative. -/
def tick : Ink R[ε] →+ R :=
  AddMonoidHom.mk' raw (by
    intro a b
    have u := (un (a+b)).isUnit.map (red R)
    apply (show IsUnit (a+b).val.fst from u).mul_right_cancel
    rw [raw_eq, val_add, TrivSqZeroExt.fst_mul]
    simp [← raw_eq]; ring)

lemma tick_val (a : Ink R[ε]) : a.val.fst * tick a = a.val.snd := by
  rw [mul_comm]; exact raw_eq a

@[simp] lemma tick_map (φ : R →+* S) (a : Ink R[ε]) :
    tick (map (mapCoeff φ) a) = φ (tick a) := by
  simp [tick,raw,←map_neg]

@[simp] lemma tick_constant (a : Ink R) : tick (map (algebraMap R R[ε]) a) = 0 := by
  change raw _ = _
  simp [raw]

lemma tick_ext (a : Ink R[ε]) (r : R) (h : a.val.fst * r = a.val.snd) : tick a = r :=
  (show IsUnit a.val.fst from (un a).isUnit.map (red R)).mul_left_cancel
    ((tick_val a).trans h.symm)

end Ink

variable [IsLocalRing R] [IsLocalRing S]
variable {k : Type} [Field k] {X Y X' Y' : AGp (Sp k)}
  {s : (Sp k).pt R} {t : (Sp k).pt S}

@[simp] lemma tick_toric_dual (v : (GmGroup k).Lie s) :
    Ink.tick (Ink.toric _ v.dualPt) = gmLie s v := by
  apply Ink.tick_ext
  rw [show (Ink.toric _ v.dualPt).val = ⟨_,_⟩ from gmPt_dualPt v]
  exact one_mul _

/-- Raw ink. -/
def hue (a : X.alg.X.Rawˣ) (x : X.pt s) : Ink R := Ink.fromU (x.val.evalU a)

lemma tick_hue (a : X.alg.X.Rawˣ) (x : X.pt s) (v : X.Lie s) :
    Ink.tick (hue a (X.liftDual s x + v.dualPt)) = logDerivRaw x a v := by
  apply Ink.tick_ext
  rw [show (hue a _).val = (X.liftDual s x + v.dualPt).val.eval a from rfl,
    ← dualPt_translate,Scheme.Hom.Tangent.eval_dualPt]
  exact mul_logDerivRaw x a v

omit [IsLocalRing R] [IsLocalRing S] in
lemma mapLiftDual (φ : R →+* S) (h : s.map φ = t) (x : X.pt s) :
    X.map (mapCoeff φ) (thick_map φ h) (X.liftDual s x) = X.liftDual t (X.map φ h x) := by
  simp [liftDual, map_map, mapCoeff_comp_algebraMap]

lemma hue_tr {L : X.alg.X.Line} {a : X.alg.X.Rawˣ} (φ : R →+* S) (h : s.map φ = t)
    (x : X.pt s) (ha : L.RegAt x.val.support a.val) :
    hue a (X.map φ h x) = tr L φ x.val + Ink.map φ (hue a x) :=
  Ink.un.injective (LineBundle.evalU_travel x.val φ ha)

lemma tick_jet (L : X.alg.X.Line) (φ : R →+* S) (h : s.map φ = t)
    (x : X.pt s) (v : X.Lie s) :
    X.coEval t ((X.jetCode L).val φ h (X.rawEquiv _ x)) (X.lieMap φ h v) =
      Ink.tick (tr L (mapCoeff φ) (X.liftDual s x + v.dualPt).val) := by
  obtain ⟨a,ha⟩ := L.exists_frame' x.val.support
  have j := hue_tr (mapCoeff φ) (thick_map φ h) (X.liftDual s x + v.dualPt)
    (L := L) (a := a) (by rw [← dualPt_translate]; simpa using ha)
  rw [← d_jetFrame _ _ _ ha,Cochain.d_val,map_sub,LinearMap.sub_apply,
    transferPt_rawEquiv,coEval_map,coEval_jetFrame,coEval_jetFrame,
    ← tick_hue, ← tick_hue, dualPt_lieMap, ← mapLiftDual, ← map_add,j]
  simp

lemma jet_zero (L : X.alg.X.Line) (φ : R →+* S) (h : s.map φ = t) :
    (X.jetCode L).val φ h (X.rawEquiv _ 0) = 0 := by
  have e : (Sp.pt (.id k)).map s.toRingHom = s := by simp
  simpa [transferPt_rawEquiv,local_jetCode] using
    ((X.jetCode L).cocycle s.toRingHom e φ h (X.rawEquiv _ 0)).symm

lemma exists_hue
    (f : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}, X.pt s → Ink R)
    (m : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S} (φ : R →+* S) [IsLocalHom φ]
      (h : s.map φ = t) (x : X.pt s), f (X.map φ h x) = Ink.map φ (f x)) :
    ∃ a : X.alg.X.Rawˣ, ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x : X.pt s), hue a x = f x := by
  let b : (GmGroup k).Cochain X.alg :=
    ⟨fun x => (Ink.toric _).symm (f ((X.rawEquiv _).symm x))⟩
  have l : b.Local := by
    constructor
    intro R S _ _ _ _ s t φ _ h x
    obtain ⟨x,rfl⟩ := (X.rawEquiv _).surjective x
    simp [b,m,transferPt_rawEquiv]
  exact ⟨b.unit, fun x => (Ink.un.injective (l.unit_eval (X.rawEquiv _ x)) :
      hue b.unit x = Ink.toric _ _).trans (by simp [b])⟩

lemma shift_right (x : X.pt s) (v : Y.Lie s) :
    (X.prod Y).liftDual s ((inl X Y).pt s x) + ((inr X Y).d s v).dualPt =
      pairPt (X.liftDual s x) v.dualPt := by
  rw [← pairPt_fst_snd (_ + _)]
  simp

lemma right_form
    (f : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      X.pt s → Y.pt s → Ink R)
    (m : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S} (φ : R →+* S) [IsLocalHom φ]
      (h : s.map φ = t) (x : X.pt s) (y : Y.pt s),
      f (X.map φ h x) (Y.map φ h y) = Ink.map φ (f x y))
    (x : X.pt s) :
    ∃ b : Y.Lie s →ₗ[R] R, ∀ v, b v = Ink.tick (f (X.liftDual s x) v.dualPt) := by
  obtain ⟨a,ha⟩ := exists_hue (fun z => f ((fst X Y).pt _ z) ((snd X Y).pt _ z))
    (by intros; simp [m])
  refine ⟨logDerivRaw ((inl X Y).pt _ x) a ∘ₗ (inr X Y).d s, fun v => ?_⟩
  rw [LinearMap.comp_apply, ← tick_hue, shift_right, ha]; simp

def tip (B : Biext X Y) (φ : R →+* S) (x : X.pt s) (v : Y.Lie s) : S :=
  Ink.tick (gap B.L (mapCoeff φ) (X.liftDual s x) v.dualPt)

local instance (φ : R →+* S) [IsLocalHom φ] : IsLocalHom (mapCoeff φ) where
  map_nonunit _ h := IsLocalHom.map_nonunit (f := red R) _
    (IsLocalHom.map_nonunit (f := φ) _ (h.map (red S)))

@[simp] lemma tip_local (B : Biext X Y) (φ : R →+* S) [IsLocalHom φ]
    (x : X.pt s) (v : Y.Lie s) : tip B φ x v = 0 := by simp [tip]

namespace Biext

variable (B : Biext X Y)

lemma exists_d (x x' : X.pt s) :
    ∃ b : Y.Lie s →ₗ[R] R, ∀ v,
      b v = Ink.tick (B.l (X.liftDual s x) (X.liftDual s x') v.dualPt) := by
  simpa using right_form (fun z => B.l ((fst X X).pt _ z) ((snd X X).pt _ z))
    (by intros; simp [B.local_l]) (pairPt x x')

/-- Differentiate the left law at y=0. -/
def d (x x' : X.pt s) : Y.Lie s →ₗ[R] R := (B.exists_d x x').choose

lemma d_apply (x x' : X.pt s) (v : Y.Lie s) :
    B.d x x' v = Ink.tick (B.l (X.liftDual s x) (X.liftDual s x') v.dualPt) :=
  (B.exists_d x x').choose_spec v

@[simp] lemma d_zero_one (x : X.pt s) : B.d 0 x = 0 := by ext; simp [d_apply]

@[simp] lemma d_zero_two (x : X.pt s) : B.d x 0 = 0 := by ext; simp [d_apply]

lemma comm_d (x x' : X.pt s) : B.d x x' = B.d x' x := by
  ext; rw [d_apply,d_apply,B.comm_l]

lemma assoc_d (a b c : X.pt s) :
    B.d (a+b) c + B.d a b = B.d a (b+c) + B.d b c := by
  ext; simp only [LinearMap.add_apply,d_apply,map_add (X.liftDual _),← map_add Ink.tick]
  rw [B.assoc_l]

lemma move_d (φ : R →+* S) (h : s.map φ = t) (x x' : X.pt s) (v : Y.Lie s) :
    B.d (X.map φ h x) (X.map φ h x') (Y.lieMap φ h v) =
      tip B φ (x+x') v - tip B φ x v - tip B φ x' v + φ (B.d x x' v) := by
  simp [d_apply,dualPt_lieMap,tip,←mapLiftDual,B.move_l]

end Biext

section
variable {k' : Type} [Field k'] {u : Sp k ⟶ Sp k'} {Z : AGp (Sp k')}
  {s' : (Sp k').pt R}

omit [IsLocalRing R] in
lemma cart_liftDual (a : Cart u X Z) (e : u.pt s = s') (x : X.pt s) :
    a.pt (thick_pt e) (X.liftDual s x) = Z.liftDual s' (a.pt e x) :=
  a.pt_map e (thick_pt e) _ rfl rfl x

variable {Z' : AGp (Sp k')} (B : Biext Z Z') (a : Cart u X Z) (b : Cart u Y Z')

lemma Biext.base_d (e : u.pt s = s') (x x' : X.pt s) (v : Y.Lie s) :
    (B.base a b).d x x' v = B.d (a.pt e x) (a.pt e x') (b.d e v) := by
  rw [d_apply,d_apply,B.base_l _ _ (thick_pt e),cart_liftDual,cart_liftDual,Cart.dualPt_d]

lemma tip_base (e : u.pt s = s') (φ : R →+* S) (x : X.pt s) (v : Y.Lie s) :
    tip (B.base a b) φ x v = tip B φ (a.pt e x) (b.d e v) := by
  rw [tip,tip,Biext.base_L,gap_carry _ _ _ (thick_pt e),cart_liftDual,Cart.dualPt_d]

end

/-- Adjoint pair with specified isomorphism. A frame from B at
(x, gy) maps to a frame from C at (fx, y) by adding `val x y`. -/
def Slant (B : Biext X Y) (C : Biext X' Y') (f : X ⟶ X') (g : Y' ⟶ Y) :=
  Gauge (B.pull (𝟙 _) g) (C.pull f (𝟙 _))

namespace Slant

variable {B : Biext X Y} {C : Biext X' Y'} {f : X ⟶ X'} {g : Y' ⟶ Y} (σ : Slant B C f g)

def gauge : Gauge (B.pull (𝟙 _) g) (C.pull f (𝟙 _)) := σ

def val (x : X.pt s) (y : Y'.pt s) : Ink R := σ.gauge.val x y

def refl (B : Biext X Y) : Slant B B (𝟙 _) (𝟙 _) := Gauge.refl _

@[simp] lemma refl_val (x : X.pt s) (y : Y.pt s) : (refl B).val x y = 0 := rfl

@[simp] lemma zero_left (y : Y'.pt s) : σ.val 0 y = 0 := σ.gauge.zero_left y
@[simp] lemma zero_right (x : X.pt s) : σ.val x 0 = 0 := σ.gauge.zero_right x

lemma move (φ : R →+* S) (h : s.map φ = t) (x : X.pt s) (y : Y'.pt s) :
    σ.val (X.map φ h x) (Y'.map φ h y) =
      gap C.L φ (f.pt s x) y - gap B.L φ x (g.pt s y) + Ink.map φ (σ.val x y) := by
  simpa [val] using σ.gauge.move φ h x y

lemma at_local (φ : R →+* S) [IsLocalHom φ] (h : s.map φ = t) (x : X.pt s) (y : Y'.pt s) :
    σ.val (X.map φ h x) (Y'.map φ h y) = Ink.map φ (σ.val x y) :=
  σ.gauge.at_local φ h x y

lemma left (x x' : X.pt s) (y : Y'.pt s) :
    σ.val (x+x') y =
      C.l (f.pt s x) (f.pt s x') y - B.l x x' (g.pt s y) + σ.val x y + σ.val x' y := by
  simpa [val] using σ.gauge.left x x' y

lemma right (x : X.pt s) (y y' : Y'.pt s) :
    σ.val x (y+y') =
      C.r (f.pt s x) y y' - B.r x (g.pt s y) (g.pt s y') + σ.val x y + σ.val x y' := by
  simpa [val] using σ.gauge.right x y y'

def d (x : X.pt s) : Y'.Lie s →ₗ[R] R := (right_form σ.val σ.at_local x).choose

lemma d_apply (x : X.pt s) (v : Y'.Lie s) :
    σ.d x v = Ink.tick (σ.val (X.liftDual s x) v.dualPt) :=
  (right_form σ.val σ.at_local x).choose_spec v

@[simp] lemma refl_d (x : X.pt s) : (refl B).d x = 0 := by ext; simp [d_apply]

@[simp] lemma d_zero : σ.d (0 : X.pt s) = 0 := by ext; simp [d_apply]

lemma move_d (φ : R →+* S) (h : s.map φ = t) (x : X.pt s) (v : Y'.Lie s) :
    σ.d (X.map φ h x) (Y'.lieMap φ h v) =
      tip C φ (f.pt s x) v - tip B φ x (g.d s v) + φ (σ.d x v) := by
  simp [d_apply,dualPt_lieMap,←mapLiftDual,σ.move,tip]

lemma d_add (x x' : X.pt s) (v : Y'.Lie s) :
    σ.d (x+x') v =
      C.d (f.pt s x) (f.pt s x') v - B.d x x' (g.d s v) + σ.d x v + σ.d x' v := by
  simp [d_apply,σ.left,Biext.d_apply]

lemma exists_base {k₂ : Type} [Field k₂] {u : Sp k₂ ⟶ Sp k}
    {U V U' V' : AGp (Sp k₂)}
    {a : Cart u U X} {b : Cart u V Y} {a' : Cart u U' X'} {b' : Cart u V' Y'}
    {f₂ : U ⟶ U'} {g₂ : V' ⟶ V} (hf : a.Comm a' f₂ f) (hg : b'.Comm b g₂ g) :
    ∃ τ : Slant (B.base a b) (C.base a' b') f₂ g₂,
      ∀ {R : Type} [CommRing R] [IsLocalRing R]
        {s : (Sp k₂).pt R} {s' : (Sp k).pt R}
        (e : u.pt s = s') (x : U.pt s) (y : V'.pt s),
        τ.val x y = σ.val (a.pt e x) (b'.pt e y) := by
  unfold val gauge Slant
  rw [Biext.pull_base B a.comm_id hg, Biext.pull_base C hf b'.comm_id]
  exact ⟨σ.gauge.base a b', fun e x y => σ.gauge.base_val a b' e x y⟩

end Slant

lemma Gauge.exists_slant {B : Biext X Y} {C : Biext X' Y} {f : X ⟶ X'}
    (α : Gauge B (C.pull f (𝟙 _))) :
    ∃ σ : Slant B C f (𝟙 _),
      ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
        (x : X.pt s) (y : Y.pt s), σ.val x y = α.val x y := by
  unfold Slant.val Slant.gauge Slant
  rw [Biext.pull_id]
  exact ⟨α, fun _ _ => rfl⟩

lemma Gauge.exists_slant_id {B C : Biext X Y} (α : Gauge B C) :
    ∃ σ : Slant B C (𝟙 _) (𝟙 _),
      ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
        (x : X.pt s) (y : Y.pt s), σ.val x y = α.val x y := by
  unfold Slant.val Slant.gauge Slant
  rw [Biext.pull_id,Biext.pull_id]
  exact ⟨α, fun _ _ => rfl⟩

/-! Auxiliary tools. -/

lemma extension_exists {c : Y.Code X.alg} (zc : c.ZLT)
    (f : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      X.pt s → X.pt s → Y.pt s)
    (m : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S} (φ : R →+* S)
      (h : s.map φ = t) (x y : X.pt s),
      f (X.map φ h x) (X.map φ h y) =
        c.val φ h (X.rawEquiv _ (x+y)) - c.val φ h (X.rawEquiv _ x) -
          c.val φ h (X.rawEquiv _ y) + Y.map φ h (f x y))
    (cm : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x y : X.pt s), f x y = f y x)
    (a : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x y z : X.pt s), f (x+y) z + f x y = f x (y+z) + f y z) :
    ∃ (G : AGp (Sp k)) (i : Y ⟶ G) (p : G ⟶ X) (r : c.ExtRep i p),
      ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (x y : G.pt s),
        r.val (x+y) = f (p.pt s x) (p.pt s y) + r.val x + r.val y := by
  let b : Y.Cochain (X.alg.prod X.alg) :=
    ⟨fun z => f (X.run (SFT.fst ..) z) (X.run (SFT.snd ..) z)⟩
  have v {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (x y : X.pt s) :
      b.binary x y = f x y := by simp [Cochain.binary, b, duo, run]
  have L : c.IsLaw b := by
    constructor
    · apply (b.d_eq _).mpr
      intro _ _ _ _ _ _ s t φ h z
      obtain ⟨x,y,rfl⟩ := exists_duo z
      rw [transfer_duo, ← Cochain.binary, ← Cochain.binary, v, v, m]
      simp [Code.defect,duo]
    · intros; rw [v,v]; apply cm
    · intros; rw [v,v,v,v,add_comm,a,add_comm]
  obtain ⟨G,i,p,r,d⟩ := L.exists_extRep zc
  exact ⟨G,i,p,r,fun x y => by rw [d,v]; abel⟩

section
variable {k' : Type} [Field k'] {u : Sp k ⟶ Sp k'} {U V : AGp (Sp k')}

lemma cart_exists
    (f : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R},
      X.pt s → U.pt (u.pt s))
    (m : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S} (φ : R →+* S)
      (h : s.map φ = t) (x : X.pt s),
      f (X.map φ h x) = U.map φ (along u φ h) (f x))
    (a : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x y : X.pt s), f (x+y) = f x + f y)
    (b : ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : (Sp k).pt R),
      Function.Bijective (f (s := s))) :
    ∃ c : Cart u X U, ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
      (x : X.pt s), c.pt rfl x = f x := by
  let c := U.cart u
  obtain ⟨g,hg⟩ := exists_hom_of_local (fun _ x => (c.pt rfl).symm (f x))
    (fun φ x => (c.pt rfl).injective (by
      simp [m,c.pt_map rfl rfl φ rfl (along u φ rfl)])) (by intros; rw [a,map_add])
  have := isIso_of_local g (fun s => by
    rw [funext (hg s)]
    exact (c.pt rfl).symm.bijective.comp (b s))
  exact ⟨((Cart.ofIso (asIso g)).comp c).cast (Category.id_comp u),
    fun x => by
      rw [Cart.cast_pt,Cart.comp_pt _ _ (Scheme.pt.pt_id _) rfl,Cart.ofIso_pt]
      simp [hg]⟩

lemma comm_of_local {a : Cart u X U} {b : Cart u Y V} {f : X ⟶ Y} {g : U ⟶ V}
    (m : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (x : X.pt s),
      b.pt rfl (f.pt s x) = g.pt _ (a.pt rfl x)) :
    a.Comm b f g := by
  have e : f = a.liftMap b g :=
    Hom.ext_local fun s x => (b.pt rfl).injective (by rw [m,Cart.pt_liftMap])
  rw [e]
  apply Cart.comm_liftMap

end

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
