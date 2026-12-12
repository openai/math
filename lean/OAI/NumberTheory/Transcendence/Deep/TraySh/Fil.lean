module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.OmegaApply
public import OAI.NumberTheory.Transcendence.Deep.Tray.Gr

/-!
# Filtration and graded pieces

Sheaf versions. Underlying stalks are the frame complexes. We package
some useful consequences of filtered quasi-isomorphisms. For Ω over
a fine base, Fil coincides with stupid cutoff.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

variable {J : Type*} [Category* J]

namespace TraySh
variable {S T U : Site} {A : TraySh S} {B : TraySh T} {C : TraySh U}

variable {f : Geom T S} {A' : TraySh S}

@[implicit_reducible]
def fil (A : TraySh S) (i : ℕ) : A.cdga.cx.Subcomplex where
  stalk x := (A.stalk x).fil i
  isOpen n := (A.open_F i).preimage (A.cdga.map_piece_val n)

lemma fil_anti (A : TraySh S) : Antitone A.fil :=
  fun _ _ h x => (A.stalk x).fil_anti h

lemma fil_zero_qiso (A : TraySh S) : (A.fil 0).ι.Qiso := fun x => (A.stalk x).fil_zero_qiso

lemma stable_fil {R : Type*} [CommRing R] (c : A.cdga.ConstMap R) (i : ℕ) :
    letI := c.scalar
    (A.fil i).Stable R :=
  letI := c.scalar
  ⟨fun x => (A.stalk x).stable_fil i (c.app x)⟩

namespace Map

lemma mapsTo_fil (u : Map f A B) (i : ℕ) :
    u.cdga.cx.MapsTo (A.fil i) (B.fil i) := fun x => (u.app x).mapsTo_fil i

abbrev fil (u : Map f A B) (i : ℕ) :
    (A.fil i).cx.Arrow (B.fil i).cx := u.cdga.cx.restrict (u.mapsTo_fil i)

lemma fil_app (u : Map f A B) (i : ℕ) (x) :
    (u.fil i).app x = (u.app x).fil i := rfl

abbrev filHom (u : A.Hom A') (i : ℕ) :
    (A.fil i).cx.Hom (A'.fil i).cx := u.cdga.cxHom.restrict (u.mapsTo_fil i)

lemma filHom_arrow (u : A.Hom A') (i : ℕ) :
    (u.filHom i).arrow = u.fil i := rfl

lemma FQ.fil_qiso {u : A.Hom A'} (hu : u.FQ) (i : ℕ) :
    (u.filHom i).Qiso :=
  fun x => hu x i

end Map

@[implicit_reducible]
def gr (A : TraySh S) (i : ℕ) := ((A.trunc i.succ).fil i).cx

lemma gr_stalk (A : TraySh S) (i : ℕ) (x) : (A.gr i).stalk x = (A.stalk x).gr i := rfl

abbrev incFil (A : TraySh S) (i : ℕ) :=
  CxSh.Subcomplex.inclusion (A.fil_anti (Nat.le_succ i))

abbrev toGr (A : TraySh S) (i : ℕ) : (A.fil i).cx.Hom (A.gr i) :=
  (A.toTrunc i.succ).filHom i

lemma toGr_app (A : TraySh S) (i : ℕ) (x) : (A.toGr i).app x = (A.stalk x).toGr i := rfl

lemma gr_shortExact (A : TraySh S) (i : ℕ) :
    CxSh.ShortExact (A.incFil i) (A.toGr i) :=
  fun x => (A.stalk x).gr_shortExact i

namespace Map

abbrev gr (u : Map f A B) (i : ℕ) : (A.gr i).Arrow (B.gr i) :=
  (u.truncMap (le_refl (i.succ : ℕ∞))).fil i

lemma gr_app (u : Map f A B) (i : ℕ) (x) :
    (u.gr i).app x = (u.app x).gr i := rfl

lemma incFil_sq (u : Map f A B) (i : ℕ) :
    (B.incFil i).arrow.comp (u.fil (i+1)) = (u.fil i).comp (A.incFil i).arrow :=
  CxSh.Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) (fun _ => HEq.rfl)

lemma toGr_sq (u : Map f A B) (i : ℕ) :
    (B.toGr i).arrow.comp (u.fil i) = (u.gr i).comp (A.toGr i).arrow :=
  CxSh.Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm)
    (fun x => heq_of_eq ((u.app x).gr_toGr i).symm)

end Map
end TraySh

namespace TrayCoeffs
variable {S T : Sites J} {A A' : TrayCoeffs S} {B : TrayCoeffs T}
variable {f : T.Map S}

@[implicit_reducible]
def fil (A : TrayCoeffs S) (i : ℕ) : A.cdga.cx.Subcomplex where
  obj j := (A.obj j).fil i
  mapsTo e := (A.move e).mapsTo_fil i

lemma fil_obj (i : ℕ) (j) : A.fil i j = (A.obj j).fil i := rfl

lemma fil_anti (A : TrayCoeffs S) : Antitone A.fil :=
  fun _ _ h x => (A.obj x).fil_anti h

lemma fil_zero_qiso (A : TrayCoeffs S) : (A.fil 0).ι.Qiso := fun x => (A.obj x).fil_zero_qiso

lemma stable_fil {R : Type*} [CommRing R] (c : A.cdga.ConstMap R) (i : ℕ) :
    letI := c.scalar
    (A.fil i).Stable R :=
  letI := c.scalar
  ⟨fun j => TraySh.stable_fil (c.app j) i⟩

namespace Map

lemma mapsTo_fil (u : Map f A B) (i : ℕ) :
    u.cdga.cx.MapsTo (A.fil i) (B.fil i) := fun x => (u.app x).mapsTo_fil i

abbrev fil (u : Map f A B) (i : ℕ) :
    (A.fil i).cx.Arrow (B.fil i).cx := u.cdga.cx.restrict (u.mapsTo_fil i)

lemma fil_app (u : Map f A B) (i : ℕ) (x) :
    (u.fil i).app x = (u.app x).fil i := rfl

abbrev filHom (u : A.Hom A') (i : ℕ) :
    (A.fil i).cx.Hom (A'.fil i).cx := u.cdga.cxHom.restrict (u.mapsTo_fil i)

lemma filHom_arrow (u : A.Hom A') (i : ℕ) :
    (u.filHom i).arrow = u.fil i := rfl

lemma FQ.fil_qiso {u : A.Hom A'} (hu : u.FQ) (i : ℕ) :
    (u.filHom i).Qiso :=
  fun x => (hu x).fil_qiso i

end Map

end TrayCoeffs

namespace DiffCoeffs.AllowsBase
universe v
variable {R : Type*} [CommRing R]
variable {X : Sites J} {P : PLRingCoeffs.{_, v, v} X} {D : DiffCoeffs P}
variable {c : PLRingCoeffs.Chart (Prelog.units R).bundle P} (h : D.AllowsBase c)

lemma fil_eq_cut (i : ℕ) :
    h.baseTray.fil i = D.cdga.cx.cut i := by
  refine Coeffs.Subcomplex.ext fun j => CxSh.Subcomplex.ext fun x =>
    Cx.Subcomplex.ext fun n y => ?_
  change y.val ∈ ((h j x).tray (.basic R)).F i ↔ (¬ (i : ℤ) ≤ n → y = 0)
  rw [(h j x).fine_F _ rfl]
  refine Iff.trans (((D.obj j).stalk x).cdga_graded.stupid_piece y.property) ?_
  rw [or_iff_not_imp_left]
  exact imp_congr_right fun _ => ⟨fun e => GA.Piece.ext e, fun e => congrArg GA.Piece.val e⟩

end DiffCoeffs.AllowsBase

namespace Coeffs.Arrow

variable {S T U V : Sites J} {A : Coeffs S} {B : Coeffs T}
    {C : Coeffs U} {D : Coeffs V}

lemma restrict_congr {x : A.Subcomplex} {y : B.Subcomplex}
    {f g : A.Arrow B} (e : f = g) (m : f.MapsTo x y) (m' : g.MapsTo x y) :
    f.restrict m = g.restrict m' := by
  subst g; rfl

lemma restrict_square {x : A.Subcomplex} {y : B.Subcomplex} {z : C.Subcomplex} {w : D.Subcomplex}
    {f : A.Arrow B} {g : B.Arrow D} {f' : A.Arrow C} {g' : C.Arrow D}
    (e : g.comp f = g'.comp f')
    {mf : f.MapsTo x y} {mg : g.MapsTo y w} {mf' : f'.MapsTo x z} {mg' : g'.MapsTo z w} :
    (g.restrict mg).comp (f.restrict mf) = (g'.restrict mg').comp (f'.restrict mf') := by
  rw [restrict_comp, restrict_comp]
  exact restrict_congr e _ _

end Coeffs.Arrow

end OAI.NumberTheory.Transcendence
