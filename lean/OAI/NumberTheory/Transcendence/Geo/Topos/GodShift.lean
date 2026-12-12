module

public import OAI.NumberTheory.Transcendence.Geo.Topos.GodAction
public import OAI.NumberTheory.Transcendence.Geo.Topos.FiberSeq

/-!
# Godement resolutions and shift

`X.godShift n`, `X.cochainsShift n U`, `X.rgShift n`:
isomorphisms to the shift of the corresponding construction on X.
Made via cupping with the degree-n generator of single n ℤ.
(The cup sign is important!)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

open Function
open Cx.Tower (vdeg)
open scoped Cx.Tower

variable {R : Site} {S : Site} {T : Site}
variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S}
variable {X' : CxSh S} {Y' : CxSh S} {Z' : CxSh S}
variable {A : CxSh T} {B : CxSh T} {C : CxSh T}
variable {K : Type*} [Ring K]
variable {i j k n : ℤ}

-- Evaluation of a global section at a point
abbrev pointOfGlobal (X : CxSh S) (p : S.pt) : X.globalCx ⟶ₖ X.stalk p :=
  X.sectionEval (Sh.const S Unit) p ()

namespace Pairing

variable (P : Pairing X Y Z)

/-- A (graded) global section acts through isomorphisms in every degree. -/
def LeftIso (e : X.globalCx.E n) : Prop :=
  ∀ p ⦃j k⦄ (h : n+j=k), Bijective ((P.app p).f h ((X.pointOfGlobal p).f n e))

variable {P} {e : X.globalCx.E n}

lemma leftIso_of_section
    (h : ∀ (W : S.Obj) ⦃j k⦄ (g : n+j=k),
      Bijective ((P.onSection (S.yon W)).f g ((X.globalRes _).f n e))) :
    P.LeftIso e := by
  intro p j k g
  constructor
  · intro x y eqn
    obtain ⟨W,w,a,b,rfl,rfl⟩ := Y.chartEval_surj₂ Y j j x y
    obtain ⟨V,v,i,rfl,hn⟩ := (Z.chartEval_eq w k
      ((P.onSection (S.yon W)).f g ((X.globalRes _).f n e) a)
      ((P.onSection (S.yon W)).f g ((X.globalRes _).f n e) b)).mp eqn
    rw [← chartEval_res, ← chartEval_res]
    exact congrArg _ ((h V g).1 hn)
  · intro z
    obtain ⟨W,w,c,rfl⟩ := Z.chartEval_surj k z
    obtain ⟨a,rfl⟩ := (h W g).2 c
    exact ⟨(Y.chartEval w).f j a,rfl⟩

private lemma viaProd {I : Type*} {M : Type*} {N : Type*} {D : I → Type*} {E : I → Type*}
    {f : M → N} (a : M → ∀ i, D i) (b : N → ∀ i, E i)
    (ha : Bijective a) (hb : Bijective b)
    (g : ∀ i, D i → E i) (hg : ∀ i, Bijective (g i))
    (w : ∀ x i, b (f x) i = g i (a x i)) : Bijective f := by
  rw [← hb.of_comp_iff', show b ∘ f = Pi.map g ∘ a from funext fun x => funext (w x)]
  exact (Bijective.piMap hg).comp ha

lemma LeftIso.sky (h : P.LeftIso e) :
    P.sky.LeftIso ((X.coact.onSection (Sh.const S Unit)).f n e) := by
  apply leftIso_of_section
  intro W j k g
  refine viaProd _ _ (extractEval_bijective Y.stalk (S.yon W) j)
    (extractEval_bijective Z.stalk (S.yon W) k)
    (fun p => Pi.map fun _ => (P.app p).f g ((X.pointOfGlobal p).f n e))
    (fun p => Bijective.piMap fun _ => h p g)
    (fun t p => funext fun w => ?_)
  let y := (Y.sky.sectionEval (S.yon W) p w).f j t
  have m := P.maps_extract p g ((X.coact.app p).f n ((X.pointOfGlobal p).f n e)) y
  have eqn := Cx.Hom.congr_f (extract_coact (A := X) p) ((X.pointOfGlobal p).f n e)
  rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply] at eqn
  rw [eqn] at m
  exact m

lemma LeftIso.step (h : P.LeftIso e) (a : ℕ) :
    (P.step a).LeftIso (((X.toStep a).onSection (Sh.const S Unit)).f n e) := by
  induction a with
  | zero => rw [toStep_zero]; exact h.sky
  | succ a ih =>
    rw [toStep_succ]
    exact ih.sky

lemma LeftIso.dataLeft (h : P.LeftIso e) (g : n+j=k) (p : S.pt) :
    Bijective (P.dataLeft g ((X.pointOfGlobal p).f n e)) := by
  let tail (a : ℕ) (t : ((Y.step a).stalk p).E (vdeg j (a+1))) :
      ((Z.step a).stalk p).E (vdeg k (a+1)) :=
    Cx.sign (n*((a+1 : ℕ) : ℤ)) •
      ((P.step a).app p).f (by vomega) (((X.toStep a).app p).f n ((X.pointOfGlobal p).f n e)) t
  refine (h p g).prodMap (Bijective.piMap (f := tail) fun a => ?_)
  exact (Involutive.bijective (Cx.sign_smul_sign_smul (n*((a+1 : ℕ) : ℤ)))).comp
    (h.step a p (show n+vdeg j (a+1)=vdeg k (a+1) by vomega))

lemma LeftIso.onCochains (h : P.LeftIso e) (U : Sh S) (g : n+j=k) :
    Bijective ((P.onCochains U).f g ((X.intoCochains U).f n ((X.globalRes U).f n e))) :=
  viaProd _ _ (Y.dataEval_bijective U j) (Z.dataEval_bijective U k)
    (fun p => Pi.map fun _ => P.dataLeft g ((X.pointOfGlobal p).f n e))
    (fun p => Bijective.piMap fun _ => h.dataLeft g p)
    (fun t _ => funext fun u => P.dataEval_left g _ t u)

lemma LeftIso.god (h : P.LeftIso e) :
    P.god.LeftIso (X.intoRsections.f n e) :=
  leftIso_of_section fun _ _ _ => h.onCochains _

end Pairing

variable (X)

instance [X.Scalar K] (n : ℤ) : (X.shift n).Scalar K where
  scalar p := (inferInstance : ((X.stalk p).shift n).Scalar K)
  map i := (X.sheets (i+n)).map_scalar

lemma sectionCx_shift (n : ℤ) (U : Sh S) :
    (X.shift n).sectionCx U = (X.sectionCx U).shift n := rfl

variable {X}

@[implicit_reducible]
def Arrow.shift (u : X.Arrow A) (n : ℤ) : (X.shift n).Arrow (A.shift n) where
  base := u.base
  app p := (u.app p).shift n
  map i := u.map (i+n)

@[simp] lemma Arrow.shift_id (n : ℤ) : (id X).shift n = .id _ := rfl

lemma Arrow.shift_comp {D : CxSh R} (v : A.Arrow D) (u : X.Arrow A) (n : ℤ) :
    (v.comp u).shift n = (v.shift n).comp (u.shift n) := rfl

lemma Hom.arrow_shift (u : X.Hom Y) (n : ℤ) :
    (u.shift n).arrow = u.arrow.shift n := rfl

namespace Shift

open Cx.shift

abbrev sphere (S : Site) (n : ℤ) : CxSh S := const S (Cx.single n ℤ)

def generator (S : Site) (n : ℤ) : (sphere S n).globalCx.E n :=
  Sheets.mkGlobal ((sphere S n).sheets n)
    (fun _ => Cx.single.mk n (1 : ℤ)) (Sheets.global_const _ _)

lemma generator_cycle (S : Site) (n : ℤ) : (sphere S n).globalCx.Cycle (generator S n) :=
  section_ext fun _ _ => rfl

def liftPair (D : Cx) (n : ℤ) :
    Cx.Pairing (Cx.single n ℤ) (D.shift n) D where
  f {i j k} g :=
    if e : i=n then
      Cx.biAdd (fun a x => Cx.single.val a • D.reindex (by omega) (val x))
        (by intros; simp [add_smul]) (by intros; simp [smul_add])
    else 0
  leibniz {i j k i' j' k'} g hi hj hk a x := by
    rw [Cx.single.d, AddMonoidHom.zero_apply, map_zero, AddMonoidHom.zero_apply, zero_add]
    by_cases e : i = n
    · subst i
      simp
      rw [smul_comm (Cx.sign n), Cx.sign_smul_sign_smul]
    · simp [e]

lemma liftPair_gen {D : Cx} (h : n+j=k) (x : (D.shift n).E j) :
    (liftPair D n).f h (Cx.single.mk n (1 : ℤ)) x = D.reindex (by omega) (val x) := by
  simp [liftPair]

lemma map₂_of_const {M : Type*} {N : S.pt → Type*} {L : S.pt → Type*}
    (a : Sheets N) (b : Sheets L) {f : ∀ p, M → N p → L p}
    (h : ∀ x, a.Map b (fun p => f p x)) :
    (Sheets.const S M).Map₂ a b f := by
  intro U s t hs ht
  apply b.locality
  intro p u
  obtain ⟨V,v,g,rfl,x,e⟩ := hs p u
  refine ⟨V,v,g,rfl,(h x (ht.res g)).congr ?_⟩
  exact fun q w => congrArg (fun m => f q m (t q _)) (congrFun (congrFun e q) w).symm

def move (X : CxSh S) (n : ℤ) :
    Pairing (sphere S n) (X.shift n) X where
  app p := liftPair (X.stalk p) n
  map {i j k} g := by
    apply map₂_of_const
    intro m V t ht
    by_cases e : i=n
    · subst i
      simp [liftPair]
      exact (X.map_reindex (show j+n=k by omega) ht).zsmul _
    · simp [liftPair, e]
      exact Sheets.good_zero _ _

lemma move_leftIso (X : CxSh S) (n : ℤ) :
    (move X n).LeftIso (generator S n) := by
  intro p j k g
  rw [show ⇑(((move X n).app p).f g (((sphere S n).pointOfGlobal p).f n (generator S n))) = fun x =>
    (X.stalk p).reindex (by omega) (val x) from funext (liftPair_gen g)]
  exact (Cx.bijective_reindex _).comp bijective_val

lemma move_linear (X : CxSh S) [X.Scalar K] (n : ℤ) :
    (move X n).RightLinear K := by
  intro p i j k g r a x
  by_cases e : i=n
  · subst i
    change (liftPair (X.stalk p) n).f g _ _ = r • (liftPair (X.stalk p) n).f g _ _
    simp [liftPair]
    rw [val_smul, Cx.reindex_smul, smul_comm]
  · simp [move, liftPair, e]

@[implicit_reducible]
def arrow (f : Geom T S) (n : ℤ) : (sphere S n).Arrow (sphere T n) :=
  Arrow.const f (.id _)

lemma maps_move (u : X.Arrow A) (n : ℤ) :
    (move X n).MapsArrow (move A n) (arrow u.base n) (u.shift n) u := by
  refine ⟨rfl,rfl,?_⟩
  intro p i j k g a x
  change (u.app p).f k ((liftPair (X.stalk _) n).f g a x) =
    (liftPair (A.stalk _) n).f g a (((u.app p).shift n).f j x)
  by_cases e : i=n
  · subst i
    simp [liftPair]
  · simp [liftPair, e]

end Shift

namespace Pairing

def actionHom (P : Pairing X Y Z) (e : X.globalCx.E n) (he : X.globalCx.Cycle e) :
    Y.Hom (Z.shift n) where
  app p := {
    f j := (P.app p).f (add_comm n j) ((X.pointOfGlobal p).f n e)
    comm {j k} g y := by
      let x := (X.pointOfGlobal p).f n e
      have hx : (X.stalk p).Cycle x := he.map _
      change Cx.sign n • (Z.stalk p).d (show _ = k+n by omega)
        ((P.app p).f (add_comm n j) x y) = (P.app p).f (add_comm n k) x _
      rw [Cx.Pairing.leibniz _ _ rfl g, hx, map_zero, AddMonoidHom.zero_apply, zero_add,
        Cx.sign_smul_sign_smul] }
  map j U t ht := P.map _ (X.map_sectionEval e (Sheets.global_const S () U)) ht

end Pairing

open Shift

namespace Shift

def godGen (S : Site) (n : ℤ) : (sphere S n).Rsections.E n :=
  (sphere S n).intoRsections.f n (generator S n)

lemma godGen_cycle (S : Site) (n : ℤ) :
    (sphere S n).Rsections.Cycle (godGen S n) := (generator_cycle S n).map _

lemma godGen_arrow (f : Geom T S) (n : ℤ) :
    (arrow f n).rg.f n (godGen S n) = godGen T n :=
  (Cx.Hom.congr_f (arrow f n).intoRsections (generator S n)).symm

end Shift

def godShift (X : CxSh S) (n : ℤ) :
    (X.shift n).god.Hom (X.god.shift n) :=
  (move X n).god.actionHom (godGen S n) (godGen_cycle S n)

lemma godShift_bijective (X : CxSh S) (n : ℤ) (p j) :
    Bijective (((X.godShift n).app p).f j) :=
  (move_leftIso X n).god p (add_comm n j)

lemma godShift_linear (X : CxSh S) [X.Scalar K] (n : ℤ) :
    (X.godShift n).Linear K :=
  fun p j r _ => (move_linear (K := K) X n).god p (add_comm n j) r _ _

lemma godShift_augment (X : CxSh S) (n : ℤ) :
    (X.godShift n).comp (X.shift n).augment = X.augment.shift n := by
  refine Hom.ext fun p => Cx.Hom.ext fun j x => ?_
  have h := (move X n).maps_augment p (add_comm n j) (Cx.single.mk n (1 : ℤ)) x
  rw [move, liftPair_gen] at h
  exact h.symm

lemma Arrow.godShift (u : X.Arrow A) (n : ℤ) :
    (A.godShift n).arrow.comp (u.shift n).god = (u.god.shift n).comp (X.godShift n).arrow := by
  refine ext ((Geom.comp_id u.base).trans (Geom.id_comp u.base).symm) (fun p =>
    heq_of_eq (Cx.Hom.ext fun j x => ?_))
  have e := congrArg (((sphere T n).god.pointOfGlobal p).f n) (godGen_arrow u.base n)
  have h := (maps_move u n).god.app p (add_comm n j)
    (((sphere S n).god.pointOfGlobal (u.base p)).f n (godGen S n)) x
  exact (congrArg (fun w => ((move A n).god.app p).f (add_comm n j) w
    (((u.shift n).god.app p).f j x)) e.symm).trans h.symm

lemma Hom.godShift (u : X.Hom Y) (n : ℤ) :
    (Y.godShift n).comp (u.shift n).god = (u.god.shift n).comp (X.godShift n) := by
  apply Hom.arrow_injective
  rw [comp_arrow, comp_arrow, arrow_shift (u.god), arrow_god, arrow_god, arrow_shift]
  exact u.arrow.godShift n

def cochainsShift (X : CxSh S) (n : ℤ) (U : Sh S) :
    (X.shift n).cochains U ⟶ₖ (X.cochains U).shift n :=
  (X.godShift n).onSection U

lemma cochainsShift_bijective (X : CxSh S) (n : ℤ) (U : Sh S) (j) :
    Bijective ((X.cochainsShift n U).f j) :=
  (move_leftIso X n).onCochains U (add_comm n j)

lemma cochainsShift_linear (X : CxSh S) [X.Scalar K] (n : ℤ) (U : Sh S) :
    (X.cochainsShift n U).Linear K :=
  (X.godShift_linear n).onSection U

lemma cochainsShift_val (X : CxSh S) (n : ℤ) (U : Sh S) (x) :
    Cx.shift.val ((X.cochainsShift n U).f j x) =
      ((move X n).onCochains U).f (add_comm n j)
        (((sphere S n).intoCochains U).f n
          (((sphere S n).globalRes U).f n (generator S n))) x := rfl

lemma cochainsShift_into (X : CxSh S) (n : ℤ) (U : Sh S) :
    (X.cochainsShift n U).comp ((X.shift n).intoCochains U) =
      (X.intoCochains U).shift n :=
  congrArg (fun k => k.onSection U) (X.godShift_augment n)

lemma Arrow.cochainsShift (u : X.Arrow A) (n : ℤ)
    {U : Sh S} {V : Sh T} (k : Sh.Piece u.base U V) :
    (A.cochainsShift n V).comp ((u.shift n).onCochains k) =
      ((u.onCochains k).shift n).comp (X.cochainsShift n U) :=
  onSection_congr (u := (A.godShift n).arrow.comp (u.shift n).god)
    (u' := (u.god.shift n).comp (X.godShift n).arrow)
    (k := k.trans (.id V)) (k' := (Sh.Piece.id U).trans k) (u.godShift n) (fun _ _ _ => rfl)

lemma Hom.cochainsShift (u : X.Hom Y) (n : ℤ) (U : Sh S) :
    (Y.cochainsShift n U).comp ((u.shift n).onCochains U) =
      ((u.onCochains U).shift n).comp (X.cochainsShift n U) :=
  congrArg (fun k => k.onSection U) (u.godShift n)

abbrev rgShift (X : CxSh S) (n : ℤ) :
    (X.shift n).Rsections ⟶ₖ X.Rsections.shift n :=
  X.cochainsShift n (Sh.const S Unit)

lemma rgShift_bijective (X : CxSh S) (n : ℤ) (j) :
    Bijective ((X.rgShift n).f j) :=
  X.cochainsShift_bijective n _ _

lemma rgShift_linear (X : CxSh S) [X.Scalar K] (n : ℤ) : (X.rgShift n).Linear K :=
  X.cochainsShift_linear n _

lemma Arrow.rgShift (u : X.Arrow A) (n : ℤ) :
    (A.rgShift n).comp (u.shift n).rg = (u.rg.shift n).comp (X.rgShift n) :=
  u.cochainsShift n (.unit _ _)

lemma Hom.rgShift (u : X.Hom Y) (n : ℤ) :
    (Y.rgShift n).comp (u.shift n).rg = (u.rg.shift n).comp (X.rgShift n) :=
  u.cochainsShift n _

lemma IsGE.shift {b} (h : X.IsGE b) (n : ℤ) : (X.shift n).IsGE (b-n) :=
  fun p => (h p).shift n

lemma BoundedBelow.shift (h : X.BoundedBelow) (n : ℤ) : (X.shift n).BoundedBelow := by
  obtain ⟨_,h⟩ := h; exact (h.shift n).boundedBelow

end OAI.NumberTheory.Transcendence.CxSh
