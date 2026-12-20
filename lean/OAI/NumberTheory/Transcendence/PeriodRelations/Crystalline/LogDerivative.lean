module

public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Frame
public import OAI.NumberTheory.Transcendence.Geo.Log.UnitDlog
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbShift

/-!
# First Chern class via the logarithmic derivative

`unitClass` is our input: an element of H²(units in degree one).
For de Rham, we compose with `dlog` given by the logarithmic derivative,
to reach H²(dR); for crystalline cohomology we'll have to provide a
derived logarithmic derivative on units of the special fibre, via
PD logarithms.

Sign: `unitClass` is **minus** the Picard `frameClass`, transported
to single 1 by `shiftEquiv` (no signs). This is chosen for compatibility
with `Picard.c1` under de Rham comparison: if z is the frame cochain,
then δ log z and d log z are cohomologous as
D log z = δ log z − d log z; Picard c₁ is −δ log z / (2πi).

Everything here applies to arbitrary sheaves of CDGAs. In particular
`dlog` is defined on units of the degree-zero piece.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open Picard

variable {S T : Site}

abbrev unitsOne (R : RingSh S) : CxSh S := R.unitsAb.single 1

def unitsOneMap {R : RingSh S} {R' : RingSh T} {f : Geom T S}
    (φ : RingSh.Map f R R') :
    (unitsOne R).Arrow (unitsOne R') :=
  (unitsArr φ).single 1

section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RingSh (TopSite X)} {R' : RingSh (TopSite Y)}

def unitClass (L : LineBundle R) : (unitsOne R).Rsections.H 2 :=
  (R.unitsAb.shiftEquiv (show (1 : ℤ) + 1 = 2 from rfl)).symm (-frameClass L)

lemma unitClass_iso {L M : LineBundle R} (h : L.Isomorphic M) :
    unitClass L = unitClass M := by
  rw [unitClass, unitClass, frameClass_eq_iff.mpr h]

lemma unitClass_mul (L M : LineBundle R) :
    unitClass (L*M) = unitClass L + unitClass M := by
  unfold unitClass
  rw [frameClass_mul, neg_add, map_add]

lemma unitClass_map {f : C(Y, X)} (φ : RingSh.Map (TopSite.map f) R R')
    (L : LineBundle R) :
    (unitsOneMap φ).rg.H 2 (unitClass L) = unitClass (φ.lineMap L) := by
  apply (R'.unitsAb.shiftEquiv (show (1 : ℤ) + 1 = 2 from rfl)).injective
  simp [unitClass, unitsOneMap, (unitsArr φ).shiftEquiv, frameClass_map]

end

variable (A : CDGASh S)

def dlogTerm : A.deg0.unitsAb.Hom (A.cx.term 1) where
  app p := {
    toFun u := ⟨_, (A.stalk p).dlogUnit_mem u.toMul⟩
    map_zero' := GA.Piece.val_injective ((A.stalk p).dlogUnit_one)
    map_add' u v := GA.Piece.val_injective ((A.stalk p).dlogUnit_mul u.toMul v.toMul)
  }
  map := by
    intro U s hs
    have hi := hs.neg
    rw [RingSh.unitsAb_good] at hs hi
    exact (A.map_piece_val 0 hi).mul (A.map_d (A.map_piece_val 0 hs))

def dlog : (unitsOne A.deg0).Hom A.cx :=
  (dlogTerm A).descSingle fun p u => by
    rw [Cx.cycle_iff rfl]
    exact GA.Piece.val_injective ((A.stalk p).d_dlogUnit u.toMul)

lemma unitsOneMap_mk {R : RingSh S} {R' : RingSh T} {f : Geom T S}
    (φ : RingSh.Map f R R') (p : T.pt) (u : Additive (R (f p))ˣ) :
    ((unitsOneMap φ).app p).f 1 (Cx.single.mk 1 u) =
      Cx.single.mk 1 (Additive.ofMul (Units.map (φ p) u.toMul)) := by
  exact Cx.single.map_mk ((unitsArr φ).app p) u

lemma dlog_mk (p : S.pt) (u : Additive (A.deg0 p)ˣ) :
    ((dlog A).app p).f 1 (Cx.single.mk 1 u) =
      ⟨_, (A.stalk p).dlogUnit_mem u.toMul⟩ := by
  rw [dlog, AbSh.Hom.descSingle_app_f, AddMonoidHom.comp_apply, Cx.single.val_mk]
  rfl

variable {A} {B : CDGASh T} {f : Geom T S} (ψ : CDGASh.Map f A B)

lemma dlog_map :
    ψ.cx.comp (dlog A).arrow = (dlog B).arrow.comp (unitsOneMap ψ.deg0) := by
  refine CxSh.Arrow.ext ((Geom.id_comp f).trans (Geom.comp_id f).symm)
    (fun p => heq_of_eq (Cx.single.desc_ext (fun u => ?_)))
  change (ψ.cx.app p).f 1 (((dlog A).app (f p)).f 1 _) =
    ((dlog B).app p).f 1 (((unitsOneMap ψ.deg0).app p).f 1 _)
  erw [dlog_mk, unitsOneMap_mk, dlog_mk]
  exact GA.Piece.val_injective ((ψ.app p).map_dlogUnit u.toMul)

lemma dlog_H (n : ℤ) (x) :
    ψ.cx.rg.H n ((dlog A).arrow.rg.H n x) =
      (dlog B).arrow.rg.H n ((unitsOneMap ψ.deg0).rg.H n x) := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Arrow.rg_comp,
      dlog_map, CxSh.Arrow.rg_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

variable {U : Site} {R : RingSh U} {g : Geom S U} (a : RingSh.Map g R A.deg0)

def dlogFrom : (unitsOne R).Arrow A.cx :=
  (dlog A).arrow.comp (unitsOneMap a)

lemma dlogFrom_mk (p : S.pt) (u : Additive (R (g p))ˣ) :
    ((dlogFrom a).app p).f 1 (Cx.single.mk 1 u) =
      ⟨_, (A.stalk p).dlogUnit_mem (Units.map (a p).toMonoidHom u.toMul)⟩ := by
  change ((dlog A).app p).f 1 (((unitsOneMap a).app p).f 1 _) = _
  erw [unitsOneMap_mk, dlog_mk]
  rfl

section

variable {R : RingSh S} {R' : RingSh T}
  (a : RingSh.Map (Geom.id S) R A.deg0)
  (b : RingSh.Map (Geom.id T) R' B.deg0)
  (φ : RingSh.Map f R R')

lemma dlogFrom_map (h : ∀ (p : T.pt) x, ψ.deg0 p (a (f p) x) = b p (φ p x)) :
    ψ.cx.comp (dlogFrom a) = (dlogFrom b).comp (unitsOneMap φ) := by
  refine CxSh.Arrow.ext ?_ (fun p => heq_of_eq (Cx.single.desc_ext (fun u => ?_)))
  · change ((Geom.id S).comp (Geom.id S)).comp f = f.comp ((Geom.id T).comp (Geom.id T))
    simp
  change (ψ.cx.app p).f 1 (((dlogFrom a).app (f p)).f 1 _) =
    ((dlogFrom b).app p).f 1 (((unitsOneMap φ).app p).f 1 _)
  erw [dlogFrom_mk, unitsOneMap_mk, dlogFrom_mk]
  refine GA.Piece.val_injective (((ψ.app p).map_dlogUnit _).trans ?_)
  change Additive (R (f p))ˣ at u
  refine congrArg (B.stalk p).dlogUnit (Units.ext ?_)
  exact h p u.toMul.val

end

section

variable {R : RingSh S} {R' : RingSh T}
  {P : PrelogSh R} {Q : PrelogSh R'}
  (D : DiffSh P) (E : DiffSh Q)

def baseDeg0 : RingSh.Map (Geom.id S) R D.cdga.deg0 :=
  ⟨D.base.toHom.stalk, D.base.toHom.good.comp (RingSh.Map.id R).good⟩

/-- dlog on a sheaf of (possibly logarithmic) de Rham algebras. -/
def formsDlog : (unitsOne R).Arrow D.cdga.cx :=
  dlogFrom (baseDeg0 D)

lemma formsDlog_mk (p : S.pt) (u : Additive (R p)ˣ) :
    ((formsDlog D).app p).f 1 (Cx.single.mk 1 u) =
      ⟨_, (D.stalk p).cdga.dlogUnit_mem (Units.map (D.stalk p).base u.toMul)⟩ :=
  dlogFrom_mk (baseDeg0 D) p u

lemma formsDlog_map {φ : RingSh.Map f R R'} {π : P.Map Q φ} (h : D.Allows E π) :
    h.map.cx.comp (formsDlog D) = (formsDlog E).comp (unitsOneMap φ) :=
  dlogFrom_map _ _ _ _ fun p x => GA.Piece.val_injective ((h p).map_of x)

end

section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RingSh (TopSite X)} {R' : RingSh (TopSite Y)}
  {P : PrelogSh R} {Q : PrelogSh R'}
  (D : DiffSh P) (E : DiffSh Q)

def formsClass (L : LineBundle R) : D.cdga.cx.Rsections.H 2 :=
  (formsDlog D).rg.H 2 (unitClass L)

lemma formsClass_iso {L M : LineBundle R} (h : L.Isomorphic M) :
    formsClass D L = formsClass D M := by rw [formsClass, formsClass, unitClass_iso h]

lemma formsClass_mul (L M : LineBundle R) :
    formsClass D (L*M) = formsClass D L + formsClass D M := by
  rw [formsClass, unitClass_mul, map_add]; rfl

lemma formsClass_map {g : C(Y, X)} {φ : RingSh.Map (TopSite.map g) R R'}
    {π : P.Map Q φ} (h : D.Allows E π) (L : LineBundle R) :
    h.map.cx.rg.H 2 (formsClass D L) = formsClass E (φ.lineMap L) := by
  rw [formsClass, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Arrow.rg_comp,
    formsDlog_map, CxSh.Arrow.rg_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply, unitClass_map]
  rfl

end

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
