module

public import OAI.NumberTheory.Transcendence.Geo.Topos.GodPairing
public import OAI.NumberTheory.Transcendence.Geo.Cx.AWFlip

/-!
# Commutativity homotopy

`P.flipHomotopy U`: the AW homotopy on Godement cochains; natural in arrows
and coefficients, zero with an ordinary section on either side.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Cx.Pairing.Homotopy

variable {X : Cx} {Y : Cx} {Z : Cx}
variable {A : Cx} {B : Cx} {C : Cx}
variable {P Q : Pairing X Y Z} {P' Q' : Pairing A B C}
variable {a : X ⟶ₖ A} {b : Y ⟶ₖ B} {c : Z ⟶ₖ C}

lemma Maps.compose {A' : Cx} {B' : Cx} {C' : Cx}
    {P'' Q'' : Pairing A' B' C'} {H : Homotopy P Q} {H' : Homotopy P' Q'} {H'' : Homotopy P'' Q''}
    {f g k} (n : H'.Maps H'' f g k) (m : H.Maps H' a b c) :
    H.Maps H'' (f.comp a) (g.comp b) (k.comp c) := by
  intro i j l e x y
  simp only [Hom.comp_f, AddMonoidHom.comp_apply, m e, n e]

lemma Maps.reflect_maps {D : Cx} {E : Cx} {F : Cx}
    {P₀ Q₀ : Pairing D E F} {H : Homotopy P Q} {H' : Homotopy P' Q'} {H₀ : Homotopy P₀ Q₀}
    (m : H.Maps H' a b c) (hc : ∀ i, Function.Injective (c.f i))
    {f g k} (n : H₀.Maps H' (a.comp f) (b.comp g) (c.comp k)) :
    H₀.Maps H f g k :=
  fun _ _ i e x y => hc i ((n e x y).trans (m e _ _).symm)

lemma Maps.reflect_bilinear {R : Type*} [Ring R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R]
    [A.Scalar R] [B.Scalar R] [C.Scalar R]
    {H : Homotopy P Q} {H' : Homotopy P' Q'}
    (m : H.Maps H' a b c) (hc : ∀ i, Function.Injective (c.f i))
    (la : a.Linear R) (lb : b.Linear R) (lc : c.Linear R) (h : H'.Bilinear R) :
    H.Bilinear R where
  left := by
    intro i j k e r x y; apply hc; rw [m, la, h.left, lc, m]
  right := by
    intro i j k e r x y; apply hc; rw [m, lb, h.right, lc, m]

def pullVia (H' : Homotopy P' Q') (m : P.Maps P' a b c) (n : Q.Maps Q' a b c)
    (hc : ∀ i, Function.Bijective (c.f i)) :
    Homotopy P Q where
  s {i j k} e := biAdd (fun x y => (c.inverse hc).f k (H'.s e (a.f i x) (b.f j y)))
    (by intros; simp) (by intros; simp)
  d_s {i j k i' j' k'} e hi hj hk x y := by
    apply (hc k').1
    rw [← Hom.comm]
    simp only [biAdd_apply, map_sub, map_add, map_zsmul, Hom.f_inverse_apply]
    rw [H'.d_s e hi hj hk, m, n, Hom.comm, Hom.comm]

lemma maps_pullVia (H' : Homotopy P' Q') (m : P.Maps P' a b c) (n : Q.Maps Q' a b c)
    (hc : ∀ i, Function.Bijective (c.f i)) :
    (H'.pullVia m n hc).Maps H' a b c :=
  fun _ _ _ _ _ _ => c.f_inverse_apply hc _

end Cx.Pairing.Homotopy

namespace CxSh.Pairing

variable {R : Site} {S : Site} {T : Site}
variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S}
variable {X' : CxSh S} {Y' : CxSh S} {Z' : CxSh S}
variable {A : CxSh T} {B : CxSh T} {C : CxSh T}
variable {K : Type*} [Ring K]
variable (P : Pairing X Y Z)
variable {U : Sh S} {U' : Sh S} {V : Sh T}
variable {i j k : ℤ}

lemma maps_flip_unpack (U : Sh S) :
    (P.flip.onCochains U).Maps (P.cosimp.sec U).flip.tot
      (Y.cochainUnpack U) (X.cochainUnpack U) (Z.cochainUnpack U) := by
  have h := P.flip.maps_cochainUnpack U
  rw [flip_cosimp, Semi.Product.flip_sec] at h
  exact h

def flipHomotopy (U : Sh S) :
    Cx.Pairing.Homotopy (P.flip.onCochains U) (P.onCochains U).flip :=
  (P.cosimp.sec U).flipHomotopy.pullVia (P.maps_flip_unpack U) (P.maps_cochainUnpack U).flip
    (Z.cochainUnpack_bijective U)

lemma flipHomotopy_unpack (U : Sh S) :
    (P.flipHomotopy U).Maps (P.cosimp.sec U).flipHomotopy
      (Y.cochainUnpack U) (X.cochainUnpack U) (Z.cochainUnpack U) :=
  Cx.Pairing.Homotopy.maps_pullVia _ _ _ _

lemma flipHomotopy_res (k : U'.Hom U) :
    (P.flipHomotopy U).Maps (P.flipHomotopy U') (Y.god.res k) (X.god.res k) (Z.god.res k) := by
  apply (P.flipHomotopy_unpack U').reflect_maps (fun i => (Z.cochainUnpack_bijective _ i).1)
  rw [cochainUnpack_res, cochainUnpack_res, cochainUnpack_res]
  exact (P.cosimp.maps_res k).flipHomotopy.compose (P.flipHomotopy_unpack U)

lemma MapsArrow.flipHomotopy {P : Pairing X Y Z} {Q : Pairing A B C} {a b c}
    (m : P.MapsArrow Q a b c) (k : Sh.Piece c.base U V) :
    (P.flipHomotopy U).Maps (Q.flipHomotopy V)
      (b.onCochains (k.rebase m.right.symm))
      (a.onCochains (k.rebase m.left.symm)) (c.onCochains k) := by
  apply (Q.flipHomotopy_unpack V).reflect_maps (fun i => (C.cochainUnpack_bijective _ i).1)
  rw [Arrow.unpack_onCochains, Arrow.unpack_onCochains, Arrow.unpack_onCochains]
  exact (m.cosimp.sec k).flipHomotopy.compose (P.flipHomotopy_unpack U)

lemma Maps.flipHomotopy {P : Pairing X Y Z} {Q : Pairing X' Y' Z'} {a b c}
    (m : P.Maps Q a b c) (U : Sh S) :
    (P.flipHomotopy U).Maps (Q.flipHomotopy U)
      (b.onCochains U) (a.onCochains U) (c.onCochains U) := by
  rw [← Hom.onCochains_arrow, ← Hom.onCochains_arrow, ← Hom.onCochains_arrow]
  exact m.arrow.flipHomotopy (.id U)

lemma MapsArrow.flipHomotopy_rg {P : Pairing X Y Z} {Q : Pairing A B C} {a b c}
    (m : P.MapsArrow Q a b c) :
    (P.flipHomotopy (Sh.const S Unit)).Maps (Q.flipHomotopy (Sh.const T Unit))
      b.rg a.rg c.rg := by
  induction m using MapsArrow.inductionOn with | ofHom f a b c m =>
  have m' : P.MapsArrow Q (.ofHom f a) (.ofHom f b) (.ofHom f c) := ⟨rfl,rfl,m⟩
  exact m'.flipHomotopy (.unit f _)

lemma Bilinear.flipHomotopy {P : Pairing X Y Z} [X.Scalar K] [Y.Scalar K] [Z.Scalar K]
    (m : P.Bilinear K) (U : Sh S) :
    (P.flipHomotopy U).Bilinear K :=
  (P.flipHomotopy_unpack U).reflect_bilinear
    (fun i => (Z.cochainUnpack_bijective U i).1)
    (Y.cochainUnpack_linear _) (X.cochainUnpack_linear _) (Z.cochainUnpack_linear _)
    (Cx.Semi.Product.Bilinear.flipHomotopy (fun n => (m.step n).onSection _))

lemma flipHomotopy_into_left (e : i+j-1=k) (s : (Y.sectionCx U).E i) (x : (X.cochains U).E j) :
    (P.flipHomotopy U).s e ((Y.intoCochains U).f i s) x = 0 := by
  apply (Z.cochainUnpack_bijective U k).1
  rw [P.flipHomotopy_unpack, map_zero]
  have h := Cx.Hom.congr_f (Y.cochainUnpack_into U) s
  rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply] at h
  rw [h, Cx.Semi.aug, Cx.Tower.aug_f_apply, Cx.Semi.Product.flipHomotopy_entry_left]

lemma flipHomotopy_into_right (e : i+j-1=k) (y : (Y.cochains U).E i) (t : (X.sectionCx U).E j) :
    (P.flipHomotopy U).s e y ((X.intoCochains U).f j t) = 0 := by
  apply (Z.cochainUnpack_bijective U k).1
  rw [P.flipHomotopy_unpack, map_zero]
  have h := Cx.Hom.congr_f (X.cochainUnpack_into U) t
  rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply] at h
  rw [h, Cx.Semi.aug, Cx.Tower.aug_f_apply, Cx.Semi.Product.flipHomotopy_entry_right]

lemma flip_onCochains_H (U : Sh S) (e : i+j=k) :
    (P.flip.onCochains U).H e = (P.onCochains U).flip.H e :=
  (P.flipHomotopy U).H_eq e

lemma flip_rg_H (e : i+j=k) : P.flip.rg.H e = P.rg.flip.H e :=
  P.flip_onCochains_H _ e

lemma flip_into_left (e : i+j=k) (s : (Y.sectionCx U).E i) (x : (X.cochains U).E j) :
    (P.flip.onCochains U).f e ((Y.intoCochains U).f i s) x =
      (P.onCochains U).flip.f e ((Y.intoCochains U).f i s) x := by
  have h := (P.flipHomotopy U).d_s rfl rfl rfl (show _ = k from by omega)
    ((Y.intoCochains U).f i s) x
  rw [P.flipHomotopy_into_left, Cx.Hom.comm, P.flipHomotopy_into_left, P.flipHomotopy_into_left,
      map_zero, smul_zero, add_zero, sub_zero] at h
  exact sub_eq_zero.mp h.symm

lemma flip_into_right (e : i+j=k) (y : (Y.cochains U).E i) (t : (X.sectionCx U).E j) :
    (P.flip.onCochains U).f e y ((X.intoCochains U).f j t) =
      (P.onCochains U).flip.f e y ((X.intoCochains U).f j t) := by
  have h := (P.flipHomotopy U).d_s rfl rfl rfl (show _ = k from by omega)
    y ((X.intoCochains U).f j t)
  rw [P.flipHomotopy_into_right, Cx.Hom.comm, P.flipHomotopy_into_right, P.flipHomotopy_into_right,
      map_zero, smul_zero, add_zero, sub_zero] at h
  exact sub_eq_zero.mp h.symm

end CxSh.Pairing
end OAI.NumberTheory.Transcendence
