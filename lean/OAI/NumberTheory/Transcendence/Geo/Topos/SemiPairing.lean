module

public import OAI.NumberTheory.Transcendence.Geo.Topos.PushPairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.Semi
public import OAI.NumberTheory.Transcendence.Geo.Cx.AW

/-!
# Alexander–Whitney product in complexes of sheaves

Via sections of totals. This avoids tacitly assuming products
commute with stalks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh.Semi

variable {R : Site} {S : Site} {T : Site}
variable {X : ℕ → CxSh S} {Y : ℕ → CxSh S} {Z : ℕ → CxSh S}
variable {X' : ℕ → CxSh S} {Y' : ℕ → CxSh S} {Z' : ℕ → CxSh S}
variable {A : ℕ → CxSh T} {B : ℕ → CxSh T} {C : ℕ → CxSh T}
variable {K : Type*} [Ring K]
variable {F : Semi X} {G : Semi Y} {J : Semi Z}
variable {F' : Semi X'} {G' : Semi Y'} {J' : Semi Z'}
variable {F₁ : Semi A} {G₁ : Semi B} {J₁ : Semi C}
variable {U : Sh S} {U' : Sh S} {V : Sh T}

@[ext] structure Product (F : Semi X) (G : Semi Y) (J : Semi Z) where
  app (n : ℕ) : Pairing (X n) (Y n) (Z n)
  comm {n} (i : Fin (n+2)) :
    (app n).Maps (app (n+1)) (F.face i) (G.face i) (J.face i)

namespace Product

variable (P : Product F G J)

def stalk (p : S.pt) : Cx.Semi.Product (F.stalk p) (G.stalk p) (J.stalk p) where
  app n := (P.app n).app p
  comm i := P.comm i p

def sec (U : Sh S) : Cx.Semi.Product (F.sec U) (G.sec U) (J.sec U) where
  app n := (P.app n).onSection U
  comm i := (P.comm i).onSection U

lemma maps_eval (p : S.pt) (u : U p) :
    (P.sec U).Maps (P.stalk p) (F.eval U p u) (G.eval U p u) (J.eval U p u) :=
  fun n => (P.app n).maps_eval U p u

lemma maps_res (k : U'.Hom U) :
    (P.sec U).Maps (P.sec U') (F.res k) (G.res k) (J.res k) :=
  fun n => (P.app n).maps_res k

def secOfTot (U : Sh S) : Cx.Pairing (F.tot.sectionCx U) (G.tot.sectionCx U) (J.tot.sectionCx U) :=
  ((P.sec U).tot.pre (F.unpack U) (G.unpack U)).post (J.pack U)

lemma secOfTot_maps (U : Sh S) :
    (P.secOfTot U).Maps (P.sec U).tot (F.unpack U) (G.unpack U) (J.unpack U) :=
  fun _ _ _ _ _ _ => J.unpack_pack _

lemma secOfTot_res (k : U'.Hom U) :
    (P.secOfTot U).Maps (P.secOfTot U') (F.tot.res k) (G.tot.res k) (J.tot.res k) := by
  apply (P.secOfTot_maps U').reflect (fun i => (J.unpack_bijective U' i).1)
  rw [unpack_res, unpack_res, unpack_res]
  exact (P.maps_res k).tot.comp (P.secOfTot_maps U)

def tot : Pairing F.tot G.tot J.tot :=
  .ofPresheaf {
    app W := P.secOfTot (S.yon W.unop)
    naturality g := P.secOfTot_res (S.yonMap g.unop) }

lemma onSection_tot (U : Sh S) :
    P.tot.onSection U = P.secOfTot U := by
  unfold tot
  apply Pairing.onSection_ofPresheaf
  exact fun _ => P.secOfTot_res

lemma maps_unpack (U : Sh S) :
    (P.tot.onSection U).Maps (P.sec U).tot (F.unpack U) (G.unpack U) (J.unpack U) := by
  rw [P.onSection_tot]
  exact P.secOfTot_maps U

set_option backward.isDefEq.respectTransparency false in
lemma maps_proj (p : S.pt) :
    (P.tot.app p).Maps (P.stalk p).tot (F.proj p) (G.proj p) (J.proj p) := by
  intro i j k h x y
  obtain ⟨W,u,a,b,rfl,rfl⟩ := F.tot.chartEval_surj₂ G.tot i j x y
  have m := (P.maps_eval (U := S.yon W) p u).tot.comp (P.maps_unpack _)
  rw [eval_unpack, eval_unpack, eval_unpack] at m
  exact m h a b

lemma maps_π :
    P.tot.Maps (P.app 0) F.π G.π J.π :=
  fun p => (P.stalk p).maps_π.comp (P.maps_proj p)

lemma maps_aug {D : CxSh S} {E : CxSh S} {L : CxSh S} (Q : Pairing D E L)
    {a : D.Hom (X 0)} {b : E.Hom (Y 0)} {c : L.Hom (Z 0)}
    (ha : F.IsAug a) (hb : G.IsAug b) (hc : J.IsAug c)
    (m : Q.Maps (P.app 0) a b c) :
    Q.Maps P.tot (F.aug a ha) (G.aug b hb) (J.aug c hc) := by
  apply Pairing.maps_of_presheaf
  intro U
  apply (P.maps_unpack _).reflect (fun i => (J.unpack_bijective _ i).1)
  dsimp only [Hom.presheaf]
  rw [unpack_aug, unpack_aug, unpack_aug]
  exact (P.sec _).maps_aug _ _ _ _ (m.onSection _)

def flip : Product G F J where
  app n := (P.app n).flip
  comm i := (P.comm i).flip

lemma flip_sec (U : Sh S) : P.flip.sec U = (P.sec U).flip := rfl

def MapsArrow (Q : Product F₁ G₁ J₁) (a : F.Arrow F₁) (b : G.Arrow G₁) (c : J.Arrow J₁) : Prop :=
  ∀ n, (P.app n).MapsArrow (Q.app n) (a.app n) (b.app n) (c.app n)

def Maps (Q : Product F' G' J') (a : F.Hom F') (b : G.Hom G') (c : J.Hom J') : Prop :=
  ∀ n, (P.app n).Maps (Q.app n) (a.app n) (b.app n) (c.app n)

namespace MapsArrow
variable {P} {Q : Product F₁ G₁ J₁} {a : F.Arrow F₁} {b : G.Arrow G₁} {c : J.Arrow J₁}

lemma left (m : P.MapsArrow Q a b c) : a.base = c.base := (m 0).left
lemma right (m : P.MapsArrow Q a b c) : b.base = c.base := (m 0).right

lemma sec (m : P.MapsArrow Q a b c) (k : Sh.Piece c.base U V) :
    (P.sec U).Maps (Q.sec V)
      (a.sec (k.rebase m.left.symm)) (b.sec (k.rebase m.right.symm)) (c.sec k) :=
  fun n => (m n).onSection k

lemma tot (m : P.MapsArrow Q a b c) :
    P.tot.MapsArrow Q.tot a.tot b.tot c.tot := by
  refine Pairing.mapsArrow_of_section m.left m.right fun W => ?_
  dsimp only
  apply (Q.maps_unpack _).reflect (fun i => (J₁.unpack_bijective _ i).1)
  rw [Arrow.unpack_tot, Arrow.unpack_tot, Arrow.unpack_tot]
  exact (m.sec (.canonical c.base (S.yon W))).tot.comp (P.maps_unpack _)

end MapsArrow

lemma Maps.tot {P} {Q : Product F' G' J'} {a : F.Hom F'} {b : G.Hom G'} {c : J.Hom J'}
    (m : Maps P Q a b c) :
    P.tot.Maps Q.tot a.tot b.tot c.tot := by
  rw [← Pairing.mapsArrow_arrow, Hom.arrow_tot, Hom.arrow_tot, Hom.arrow_tot]
  exact MapsArrow.tot fun n => (m n).arrow

def Assoc (Q : Product J F' J') (P' : Product G F' G') (Q' : Product F G' J') : Prop :=
  ∀ n, (P.app n).Assoc (Q.app n) (P'.app n) (Q'.app n)

lemma Assoc.tot {P} {Q : Product J F' J'} {P' : Product G F' G'} {Q' : Product F G' J'}
    (m : Assoc P Q P' Q') :
    P.tot.Assoc Q.tot P'.tot Q'.tot :=
  Pairing.assoc_of_section fun _ =>
    (P.maps_unpack _).reflect_assoc (Q.maps_unpack _) (P'.maps_unpack _) (Q'.maps_unpack _)
      (fun i => (J'.unpack_bijective _ i).1)
      (Cx.Semi.Product.Assoc.tot fun n => (m n).onSection _)

def LeftLinear (K : Type*) [Ring K] [∀ n, (X n).Scalar K] [∀ n, (Z n).Scalar K] : Prop :=
  ∀ n, (P.app n).LeftLinear K

lemma LeftLinear.tot [∀ n, (X n).Scalar K] [∀ n, (Z n).Scalar K]
    [F.IsLinear K] [J.IsLinear K]
    {P : Product F G J} (m : P.LeftLinear K) :
    P.tot.LeftLinear K :=
  Pairing.leftLinear_of_section fun _ =>
    (P.maps_unpack _).reflect_leftLinear (fun i => (J.unpack_bijective _ i).1)
      (F.linear_unpack _) (J.linear_unpack _)
      (Cx.Semi.Product.LeftLinear.tot fun n => (m n).onSection _)

def RightLinear (K : Type*) [Ring K] [∀ n, (Y n).Scalar K] [∀ n, (Z n).Scalar K] : Prop :=
  ∀ n, (P.app n).RightLinear K

lemma RightLinear.tot [∀ n, (Y n).Scalar K] [∀ n, (Z n).Scalar K]
    [G.IsLinear K] [J.IsLinear K]
    {P : Product F G J} (m : P.RightLinear K) :
    P.tot.RightLinear K :=
  Pairing.rightLinear_of_section fun _ =>
    (P.maps_unpack _).reflect_rightLinear (fun i => (J.unpack_bijective _ i).1)
      (G.linear_unpack _) (J.linear_unpack _)
      (Cx.Semi.Product.RightLinear.tot fun n => (m n).onSection _)

def Bilinear (K : Type*) [Ring K] [∀ n, (X n).Scalar K] [∀ n, (Y n).Scalar K]
    [∀ n, (Z n).Scalar K] : Prop :=
  ∀ n, (P.app n).Bilinear K

lemma Bilinear.tot [∀ n, (X n).Scalar K] [∀ n, (Y n).Scalar K] [∀ n, (Z n).Scalar K]
    [F.IsLinear K] [G.IsLinear K] [J.IsLinear K]
    {P : Product F G J} (m : P.Bilinear K) :
    P.tot.Bilinear K :=
  Pairing.bilinear (LeftLinear.tot (fun n => (m n).left))
    (RightLinear.tot fun n => (m n).right)

end Product
end OAI.NumberTheory.Transcendence.CxSh.Semi
