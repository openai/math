module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.FlashC
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Band
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Chatter

/-!
# Album local complex (cart:comparison)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Analysis.Langlands

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k]

section

variable {R S : CommAlgCat.{0} k} (d : Deco R)

def inkSquare : Square ℝ d.O →ₗ[ℝ] d.TSym :=
  d.tsq.comp (LinearMap.pi (fun _ => LinearMap.id))

/-- Product of forms from a pair of copies to tensor symbols. -/
def inkPair : d.O × d.O →ₗ[ℝ] d.O × d.O →ₗ[ℝ] d.TSym := by
  refine LinearMap.mk₂ ℝ (fun x y => (2 : ℝ)⁻¹ •
    inkSquare d (Square.mul ℝ x.2 y.1 - Square.mul ℝ y.2 x.1)) ?_ ?_ ?_ ?_
  · intros; simp; module
  · intros; simp; module
  · intros; simp; module
  · intros; simp; module

lemma inkPair_eq (x y) :
    inkPair d x y = (2 : ℝ)⁻¹ •
    inkSquare d (Square.mul ℝ x.2 y.1 - Square.mul ℝ y.2 x.1) := rfl

lemma ink_skew (x y) : inkPair d x y = -inkPair d y x := by
  rw [inkPair_eq,inkPair_eq,← smul_neg,← map_neg,neg_sub]

variable {d}

lemma ink_map {d' : Deco S} {f : R ⟶ S} (hf : d.Hom d' f) (x y) :
    hf.tmap (inkPair d x y) = inkPair d'
      (hf.omap x.1,hf.omap x.2) (hf.omap y.1,hf.omap y.2) := by
  rw [inkPair_eq,inkPair_eq,map_smul]
  congr 1
  change hf.tmap (d.tsq (fun _ => _)) = d'.tsq (fun _ => _)
  rw [hf.tmap_tsq]
  simp

end

namespace Lift.Setup

variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
  (U : Setup D P)

/-- Fiber of the local complex. -/
abbrev lumen (X : D.Test) : Flash ℝ where
  V := (U.dec X).O × (U.dec X).O
  M := VAt U.ext.C₀ X
  W := (U.dec X).TSym
  p := appm U.ext.π₀ X
  μ := inkPair (U.dec X)
  skew := ink_skew _

abbrev lumenRes {X Y : D.Test} (u : X ⟶ Y) : (U.lumen Y).Hom (U.lumen X) where
  v := ((U.family.hom u).omap.prodMap (U.family.hom u).omap).restrictScalars ℝ
  m := resm U.ext.C₀ u
  w := resm U.ts u
  comm _ := rfl
  mul _ _ := (ink_map (U.family.hom u) ..).symm

/-- Real local complex on the display. -/
abbrev blink : Blink ℝ D.Test where
  fiber := U.lumen
  res := U.lumenRes
  id X _ := (U.lumen X).ext rfl
    (Prod.ext (DFunLike.congr_fun (resm_id U.family.O X) _) (DFunLike.congr_fun (resm_id U.family.O X) _))
    (DFunLike.congr_fun (resm_id U.ext.C₀ X) _) (DFunLike.congr_fun (resm_id U.ts X) _)
  comp u v _ := Flash.ext _ rfl
    (Prod.ext (resm_comp_apply U.family.O u v _) (resm_comp_apply U.family.O u v _))
    (resm_comp_apply U.ext.C₀ u v _) (resm_comp_apply U.ts u v _)

abbrev spoke : U.blink.Entry (asSys U.ext.A) where
  m := appm U.ext.i₀
  natural u _ := Subtype.ext (Prod.ext (map_zero (resm U.ts u)) rfl)
  zero _ _ := rfl
  inj := U.ext.i₀_injective
  range _ y := (U.ext.i₀_π₀_exact y).mp

end Lift.Setup

lemma Flash.Hom.map_congr {F G : Flash ℝ} (f g : F.Hom G)
    (hv : ∀ x, f.v x = g.v x) (hm : ∀ x, f.m x = g.m x) (hw : ∀ x, f.w x = g.w x) (x) :
    f.map x = g.map x :=
  Flash.ext _ rfl (hv _) (hm _) (hw _)

lemma Flash.Hom.degree_map {F G : Flash ℂ} (f : F.Hom G) :
    (F.gr 2).Degree (G.gr 2) 0 f.map.toLinearMap :=
  f.degree _

lemma Flash.upC {F G : Flash ℝ} (f g : F.Hom G)
    (h : ∀ x, f.map x = g.map x) (x) : f.complex.map x = g.complex.map x :=
  Flash.both _ (h (F.re x)) (h (F.im x))

lemma Flash.compC {F G K : Flash ℝ} (f : G.Hom K) (g : F.Hom G) (p : F.Hom K)
    (h : ∀ x, f.map (g.map x) = p.map x) (x) :
    f.complex.map (g.complex.map x) = p.complex.map x :=
  Flash.both _ (h (F.re x)) (h (F.im x))

namespace Album

variable {G : Ground} {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}
  {X : (A.D P).Test} {Y : (A.D Q).Test} {Z : (A.D R).Test}

/-- The decoration arrow as hom. -/
abbrev Hop.tint (i : A.Hop X Y) :
    ((A.U Q).dec Y).Hom ((A.U P).dec X) i.b.unop := by
  rw [← i.base_dec]
  exact Deco.arrow_hom i.dec

variable (A)

def ts : A.Chord (fun P => asSys (A.U P).ts) :=
  A.dec _

lemma ts_across (f : P ⟶ Q) (X : (A.D P).Test) (x) :
    A.ts.map (.across f X) x = (A.move f).t.app X x :=
  A.dec_across _ f X x

variable {A}

lemma ts_map (i : A.Hop X Y) (x) :
    A.ts.map i x = i.tint.tmap x := by
  have e : i.dec = i.tint.arrow := Deco.arrow_ext i.base_dec
  change resm (Deco.tSheaf k) i.dec x = _
  rw [e]; rfl

variable [HaveOmega k]

def cZero (A : Album k G H) : A.Chord (fun P => asSys (A.U P).ext.C₀) :=
  let c : A.Chord (fun P => asSys (vpProd (A.U P).ts (A.U P).ds)) :=
    { map := fun i => (A.ts.map i).prodMap (A.ds.map i)
      up := fun _ _ => Prod.ext (A.ts.up ..) (A.ds.up ..)
      comp := fun _ _ _ => Prod.ext (A.ts.comp ..) (A.ds.comp ..) }
  Chord.sub c (fun P => (A.U P).ext.c₀sub) fun f X x hx => by
    change (A.ts.map (.across f X) x.1,A.ds.map (.across f X) x.2) ∈ _
    rw [A.ts_across,A.ds_across]
    exact ((A.move f).cmp.onC₀.app X ⟨x,hx⟩).prop

/-- Pull on the real local complex. -/
abbrev Hop.beam (i : A.Hop X Y) :
    ((A.U Q).lumen Y).Hom ((A.U P).lumen X) where
  v := (i.tint.omap.prodMap i.tint.omap).restrictScalars ℝ
  w := A.ts.map i
  m := A.cZero.map i
  comm _ := rfl
  mul x y := by rw [ts_map]; exact (ink_map i.tint x y).symm

lemma beam_up {X' : (A.D P).Test} (u : X ⟶ X') (x) :
    (Hop.up u).beam.map x = ((A.U P).lumenRes u).map x :=
  (Hop.up u).beam.map_congr ((A.U P).lumenRes u) (fun _ => rfl) (A.cZero.up u) (A.ts.up u) x

lemma beam_comp (i : A.Hop X Y) (j : A.Hop Y Z) (x) :
    i.beam.map (j.beam.map x) = (i.thenDo j).beam.map x :=
  Flash.ext _ rfl
    (Prod.ext (j.tint.omap_comp i.tint _).symm (j.tint.omap_comp i.tint _).symm)
    (A.cZero.comp i j _) (A.ts.comp i j _)

lemma beam_spoke (i : A.Hop X Y) (x) :
    i.beam.m ((A.U Q).spoke.m Y x) = (A.U P).spoke.m X (A.ker.map i x) :=
  Subtype.ext (Prod.ext (map_zero (A.ts.map i)) rfl)

/-- Local family with pull on hops. -/
structure Lamp (A : Album k G H) (K : Type) [Field K] [CharZero K] where
  b (P : _) : Blink K (A.D P).Test
  pull {P Q : _} {X : (A.D P).Test} {Y : (A.D Q).Test}
    (i : A.Hop X Y) : ((b Q).fiber Y).Hom ((b P).fiber X)
  up {P : _} {X Y : (A.D P).Test} (u : X ⟶ Y) (x) :
    (pull (.up u)).map x = ((b P).res u).map x
  comp {P Q R : _} {X : (A.D P).Test} {Y : (A.D Q).Test} {Z : (A.D R).Test}
    (i : A.Hop X Y) (j : A.Hop Y Z) (x) :
    (pull i).map ((pull j).map x) = (pull (i.thenDo j)).map x

abbrev Lamp.band (L : A.Lamp ℂ) : A.Band where
  V P := (L.b P).V
  a P := (L.b P).internal
  upper P := (L.b P).upper
  pull i := (L.pull i).map
  pres i := (L.pull i).degree_map
  up := L.up
  comp := L.comp

abbrev Lamp.complex (L : A.Lamp ℝ) : A.Lamp ℂ where
  b P := (L.b P).complex
  pull i := (L.pull i).complex
  up {P _ _} u := Flash.upC (L.pull (.up u)) ((L.b P).res u) (L.up u)
  comp i j := Flash.compC (L.pull i) (L.pull j) (L.pull (i.thenDo j)) (L.comp i j)

abbrev lampR (A : Album k G H) : A.Lamp ℝ where
  b P := (A.U P).blink
  pull := Hop.beam
  up := beam_up
  comp := beam_comp

abbrev lamp (A : Album k G H) := A.lampR.complex

/-- Complex local theory with transverse pullbacks. -/
abbrev glow (A : Album k G H) : A.Band := A.lamp.band

end Album
end OAI.NumberTheory.Langlands.HeckeLFunctions
