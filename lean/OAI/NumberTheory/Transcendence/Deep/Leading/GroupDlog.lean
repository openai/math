module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Divisorial
public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair
import OAI.NumberTheory.Transcendence.Geo.Ideal.FG
public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx
public import OAI.NumberTheory.Transcendence.Geo.Topos.PushCx

/-!
# Extending dlog through groupification

Lower level for dlog on varieties and SnPair, global forms.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

/-! ## Dlog, on the groupification -/

namespace Diff

variable {A : Type*} [CommRing A] {P : Prelog A} (D : Diff P)

def dlog₁Hom : P.M →* Multiplicative (D.cdga.Piece 1) where
  toFun m := .ofAdd (D.dlog₁ m)
  map_one' := by
    have he := D.Dlog_mul 1 1
    rw [one_mul, left_eq_add] at he
    exact congrArg Multiplicative.ofAdd (GA.Piece.ext he)
  map_mul' m n := congrArg Multiplicative.ofAdd (GA.Piece.ext (D.Dlog_mul m n))

/-- Dlog on the groupification, in degree one forms. -/
def gDlog₁ (x : P.G) : D.cdga.Piece 1 :=
  Multiplicative.toAdd (P.gLift D.dlog₁Hom x)

lemma gDlog₁_ι (m) : D.gDlog₁ (P.ι m) = D.dlog₁ m :=
  congrArg Multiplicative.toAdd (P.gLift_ι D.dlog₁Hom m)

lemma gDlog₁_one : D.gDlog₁ 1 = 0 :=
  congrArg Multiplicative.toAdd (map_one (P.gLift D.dlog₁Hom))

lemma gDlog₁_mul (x y) : D.gDlog₁ (x*y) = D.gDlog₁ x + D.gDlog₁ y :=
  congrArg Multiplicative.toAdd (map_mul (P.gLift D.dlog₁Hom) x y)

lemma gDlog₁_div (x y) : D.gDlog₁ (x/y) = D.gDlog₁ x - D.gDlog₁ y :=
  congrArg Multiplicative.toAdd (map_div (P.gLift D.dlog₁Hom) x y)

lemma diff_gDlog₁ (x) : D.cdga.diff rfl (D.gDlog₁ x) = 0 := by
  obtain ⟨m,n,rfl⟩ := P.ι_surj x
  rw [gDlog₁_div, gDlog₁_ι, gDlog₁_ι, map_sub]
  exact sub_eq_zero.mpr (GA.Piece.ext ((D.d_Dlog _).trans (D.d_Dlog _).symm))

variable {D} {B : Type*} [CommRing B] {Q : Prelog B} {E : Diff Q}
  {f : A →+* B} {φ : P.Hom Q f}

lemma Allows.pieceMap_gDlog₁ (h : D.Allows E φ) (x) :
    h.pieceMap 1 (D.gDlog₁ x) = E.gDlog₁ (φ.gMap x) := by
  obtain ⟨m,n,rfl⟩ := P.ι_surj x
  simp [gDlog₁_div, gDlog₁_ι]

end Diff

namespace DiffSh

variable {X : Site} {A : RingSh X} {P : PrelogSh A} (D : DiffSh P)

lemma map_gDlog₁ :
    P.gSheets.Map (D.cdga.cx.sheets 1) (fun p => (D.stalk p).gDlog₁) := by
  apply (P.gMap_add_iff' (h := D.cdga.cx.sheets 1)
    (fun p =>
      { toFun := fun x => (D.stalk p).gDlog₁ x.toMul
        map_zero' := (D.stalk p).gDlog₁_one
        map_add' := fun _ _ => (D.stalk p).gDlog₁_mul .. })).mpr
  intro U s hs
  exact (D.map_dlog₁ hs).congr (fun p _ => ((D.stalk p).gDlog₁_ι _).symm)

def gDlog₁ {z : P.GRaw} (hz : P.gGlobal z) : D.cdga.cx.globalCx.E 1 :=
  D.cdga.cx.mkSection (fun p _ => (D.stalk p).gDlog₁ (z p)) (fun _ _ _ => D.map_gDlog₁ (hz _))

lemma gDlog₁_eval {z : P.GRaw} (hz : P.gGlobal z) (p) :
    (D.cdga.cx.sectionEval (Sh.const X Unit) p ()).f 1 (D.gDlog₁ hz) =
      (D.stalk p).gDlog₁ (z p) := rfl

lemma cycle_gDlog₁ {z : P.GRaw} (hz : P.gGlobal z) : D.cdga.cx.globalCx.Cycle (D.gDlog₁ hz) :=
  CxSh.section_ext fun p _ => (D.stalk p).diff_gDlog₁ (z p)

variable {D} {Y : Site} {B : RingSh Y} {Q : PrelogSh B} {E : DiffSh Q}
  {f : Geom Y X} {a : RingSh.Map f A B} {φ : P.Map Q a}

lemma Allows.global_gDlog₁ (h : D.Allows E φ)
    {z : P.GRaw} {z' : Q.GRaw} (hz : P.gGlobal z) (hz' : Q.gGlobal z')
    (he : φ.gRawMap z = z') :
    h.map.cx.global.f 1 (D.gDlog₁ hz) = E.gDlog₁ hz' := by
  subst z'
  exact CxSh.section_ext fun p _ => (h p).pieceMap_gDlog₁ _

end DiffSh

/-! ## Trivial log on a scheme -/

namespace LogSch

variable {X Y : Scheme.{0}}

/-- Global section viewed as element of the prelog. -/
def unitRaw (X : Scheme.{0}) : Γ(X, ⊤)ˣ →* (units X).log.Raw where
  toFun u (p : X) := Units.map (X.germOs ⊤ p trivial).toMonoidHom u
  map_one' := funext fun (p : X) => map_one (Units.map (X.germOs ⊤ p trivial).toMonoidHom)
  map_mul' u v := funext fun (p : X) => map_mul (Units.map (X.germOs ⊤ p trivial).toMonoidHom) u v

lemma regOn_unitRaw (u : Γ(X, ⊤)ˣ) :
    X.RegOn Set.univ (fun p => Units.val (unitRaw X u p)) := by
  have e : (fun p : X => Units.val (unitRaw X u p)) = X.rawOf ⊤ u :=
    funext fun p => by
      change X.germOs ⊤ p trivial u.val = X.rawOf ⊤ u.val p
      exact (X.rawOf_apply u.val (show p ∈ (⊤ : X.Opens) from trivial)).symm
  exact (congrArg (fun z => X.RegOn Set.univ z) e).mpr (X.regOn_rawOf ⊤ u.val)

lemma global_unitRaw (u : Γ(X, ⊤)ˣ) : (units X).log.sheets.Global (unitRaw X u) :=
  (show X.𝒪.sheets.Global _ from
    Sheets.global_iff_regAt.mpr (fun _ => (regOn_unitRaw u _ trivial).to𝒪))

lemma unitsMap_unitRaw (f : X ⟶ Y) (u : Γ(Y, ⊤)ˣ) :
    (unitsMap f).log.rawMap (unitRaw Y u) =
      unitRaw X (Units.map f.appTop.hom u) :=
  funext fun p => Units.ext (by
    change f.mapOs p (Y.germOs ⊤ (f p) trivial u.val) =
      X.germOs ⊤ p trivial (f.appTop u.val)
    erw [f.mapOs_germOs]
    rfl)

/-- Global section viewed as element of the groupified prelog. -/
def gUnitRaw (X : Scheme.{0}) : Γ(X, ⊤)ˣ →* (units X).log.GRaw :=
  (units X).log.rawι.comp (unitRaw X)

lemma gGlobal_gUnitRaw (u : Γ(X, ⊤)ˣ) : (units X).log.gGlobal (gUnitRaw X u) :=
  (units X).log.gGlobal_rawι (global_unitRaw u)

lemma unitsMap_gUnitRaw (f : X ⟶ Y) (u : Γ(Y, ⊤)ˣ) :
    (unitsMap f).log.gRawMap (gUnitRaw Y u) =
      gUnitRaw X (Units.map f.appTop.hom u) := by
  rw [gUnitRaw, MonoidHom.comp_apply, PrelogSh.Map.gRawMap_rawι,
    unitsMap_unitRaw]
  rfl

end LogSch

open LogSch

namespace DiffSh

variable {X Y : Scheme.{0}} (D : DiffSh (units X).log)

def unitDlog (u : Γ(X, ⊤)ˣ) : D.cdga.cx.globalCx.E 1 :=
  D.gDlog₁ (gGlobal_gUnitRaw u)

lemma unitDlog_eval (u : Γ(X, ⊤)ˣ) (p) :
    (D.cdga.cx.sectionEval (Sh.const _ Unit) p ()).f 1 (D.unitDlog u) =
      (D.stalk p).dlog₁ (unitRaw X u p) :=
  (D.stalk p).gDlog₁_ι _

lemma cycle_unitDlog (u : Γ(X, ⊤)ˣ) : D.cdga.cx.globalCx.Cycle (D.unitDlog u) :=
  D.cycle_gDlog₁ _

lemma Allows.global_unitDlog {E : DiffSh (units Y).log} {D : DiffSh (units X).log}
    {f : X ⟶ Y} (h : E.Allows D (unitsMap f).log) (u : Γ(Y, ⊤)ˣ) :
    h.map.cx.global.f 1 (E.unitDlog u) =
      D.unitDlog (Units.map f.appTop.hom u) :=
  h.global_gDlog₁ _ _ (unitsMap_gUnitRaw f u)

lemma unitDlog_one : D.unitDlog 1 = 0 := by
  apply CxSh.section_ext
  intro p _
  change (D.stalk p).gDlog₁ (gUnitRaw X 1 p) = 0
  rw [map_one]
  exact (D.stalk p).gDlog₁_one

lemma unitDlog_mul (u v : Γ(X, ⊤)ˣ) : D.unitDlog (u*v) = D.unitDlog u + D.unitDlog v := by
  apply CxSh.section_ext
  intro p _
  change (D.stalk p).gDlog₁ (gUnitRaw X (u*v) p) = _
  rw [map_mul]
  exact (D.stalk p).gDlog₁_mul _ _

end DiffSh

/-! ## Extension over simple normal crossings boundary -/

namespace SnPair

open Scheme.IdealSheafData

lemma principallyOpen {S : Scheme.{0}} (A : SnPair S) :
    PrincipallyOpen A.bar.X (Set.range A.j.hom) := by
  rw [show Set.range A.j.hom = ⋂ i, ((A.D i).support : Set A.bar.X)ᶜ from
    Set.ext fun x => by rw [Set.mem_iInter]; exact A.range x]
  refine PrincipallyOpen.iInter (fun i x => ?_)
  have : ∃ a, (A.D i).stalk x = Ideal.span {a} := by
    by_cases hx : x ∈ (A.D i).support
    · obtain ⟨_, _, h⟩ := A.snc.coord x
      exact ⟨_, h ⟨i, hx⟩⟩
    · rw [mem_support_iff_stalk_ne_top, not_ne_iff] at hx
      exact ⟨1, hx.trans Ideal.span_singleton_one.symm⟩
  obtain ⟨a, e⟩ := this
  obtain ⟨s, hs, rfl⟩ := A.bar.X.exists_regAt a
  refine ⟨s, hs,
    (((A.snc.fg i).fgAt x).eventually_eq (fgAt_span_singleton hs) e).mono
      (fun y h => ?_)⟩
  change y ∉ (A.D i).support ↔ _
  rw [mem_support_iff_stalk_ne_top, h, not_ne_iff, Ideal.span_singleton_eq_top]

/-- Global units extend uniquely to groupified divisorial-log sections. -/
lemma extend_unit {S : Scheme.{0}} (A : SnPair S)
    (j : units A.U.X ⟶ divisorial A.bar.X (Set.range A.j.hom))
    (hj : j.hom = A.j.hom) (u : Γ(A.U.X, ⊤)ˣ) :
    ∃! z, (divisorial A.bar.X (Set.range A.j.hom)).log.gGlobal z ∧
      j.log.gRawMap z = gUnitRaw A.U.X u := by
  have : IsOpenImmersion j.hom := by
    change IsOpenImmersion (X := A.U.X) (Y := A.bar.X) _
    rw [hj]
    exact A.openImm
  have he := congrArg (fun f : A.U.X ⟶ A.bar.X => Set.range f) hj
  obtain ⟨z, hz, ez⟩ := PrincipallyOpen.extend_unit j A.principallyOpen he
    (unitRaw A.U.X u) (regOn_unitRaw u)
  exact ⟨z, ⟨hz, ez⟩, fun z' h' =>
    PrincipallyOpen.unique_extend j A.principallyOpen he h'.1 hz (h'.2.trans ez.symm)⟩

end SnPair

end OAI.NumberTheory.Transcendence
