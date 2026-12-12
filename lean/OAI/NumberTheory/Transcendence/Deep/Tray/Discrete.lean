module

public import OAI.NumberTheory.Transcendence.Deep.Tray.PDFil

/-!
# Discrete trays

`Tray.discrete` on a cancellative log ring P: concentrated in degree
zero with zero PD ideal. `discreteSrc`, `discreteRes` are isomorphisms
P → src and P → res.

* `discreteMap` functorial.
* `discreteLift` to map out. `basic` specializes to trivial log.
* `toDiscrete` to map in: discrete is right adjoint to residue.
* `basicRing` identifies R with residue ring of basic tray.

Mnemonic on parameters: `discrete P hp hc` has explicit logness and
cancellation proofs. For morphism constructors (e.g. `discreteMap`,
`discreteLift`, `toDiscrete`) those proofs are implicit, to be inferred
from the expected type; for the canonical maps `discreteSrc` and
`discreteRes` they are explicit.

These trays are abbreviations to aid crossing between APIs. If simp
misses a lemma due to reducing projections (e.g. `.toFrame`), try
`simp -proj`, `simp -index`, or `rw`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tray

open Function

universe u v w

section
variable (P : PLRing.{u,u}) (hp : P.log.IsLog) (hc : IsCancelMul P.M)

/-- Discrete tray of a log ring. -/
abbrev discrete : Tray := (PDFil.trivial P.A).only P PDFil.trivial_unitOK hp hc

/-- Identify P with src of discrete tray. -/
abbrev discreteSrc : P.Hom (discrete P hp hc).src :=
  (PDFil.trivial P.A).onlySrc ..

lemma discreteSrc_isIso : (discreteSrc P hp hc).IsIso :=
  PDFil.onlySrc_isIso ..

lemma discrete_at : (discrete P hp hc).At 1 :=
  (PDFil.onlyFrame_at ..).mpr PDFil.trivial_at

lemma J_eq_bot_of_at {T : Frame} (h : T.At 1) : T.J = ⊥ :=
  h.pdfil 1 le_rfl

lemma discrete_J : (discrete P hp hc).J = ⊥ :=
  J_eq_bot_of_at (discrete_at P hp hc)

/-- Identify P with residue of discrete tray. -/
def discreteRes : P.Hom (discrete P hp hc).res :=
  (discrete P hp hc).red.comp (discreteSrc P hp hc)

lemma red_discreteSrc :
    (discrete P hp hc).red.comp (discreteSrc P hp hc) = discreteRes P hp hc := rfl

lemma discreteRes_isIso : (discreteRes P hp hc).IsIso :=
  ((discrete P hp hc).red_isIso (discrete_J ..)).comp (discreteSrc_isIso ..)

lemma discrete_redTotal (x : P.A) :
    (discrete P hp hc).redTotal x = (discreteRes P hp hc).ring x :=
  (discrete P hp hc).redTotal_deg0 ((discreteSrc P hp hc).ring x)

lemma discrete_ext {T : Tray} {φ ψ : (discrete P hp hc).Hom T}
    (e : φ.src.comp (discreteSrc P hp hc) = ψ.src.comp (discreteSrc P hp hc)) :
    φ = ψ :=
  PDFil.only_ext _ _ _ _ _ e

end

section
variable {P : PLRing.{u,u}} {Q : PLRing.{v,v}} {V : PLRing.{w,w}}
    {hp : P.log.IsLog} {hq : Q.log.IsLog} {hv : V.log.IsLog}
    {hc : IsCancelMul P.M} {hc' : IsCancelMul Q.M} {hc'' : IsCancelMul V.M}
    {T S : Tray}

/-- Map out of discrete tray. -/
abbrev discreteLift (f : P.Hom T.src)
    (hd : ∀ x, T.d (f.ring x) = 0) (hl : ∀ m, T.dlog (f.map m) = 0) :
    (discrete P hp hc).Hom T :=
  (PDFil.trivial P.A).onlyLift P _ hp hc f (PDFil.trivial_map ..) hd hl

/-- Functoriality. -/
abbrev discreteMap (f : P.Hom Q) : (discrete P hp hc).Hom (discrete Q hq hc') :=
  PDFil.onlyMap f (PDFil.trivial_map ..)

lemma discreteMap_id :
    discreteMap (PLRing.Hom.id P) = Hom.id (discrete P hp hc) := rfl

lemma discreteMap_comp (g : Q.Hom V) (f : P.Hom Q) :
    discreteMap (g.comp f) = (discreteMap (hq := hv) (hc' := hc'') g).comp
      (discreteMap (hp := hp) (hc := hc) (hq := hq) (hc' := hc') f) := rfl

@[simp] lemma discreteMap_res (f : P.Hom Q) :
    (discreteMap f).res.comp (discreteRes P hp hc) =
      (discreteRes Q hq hc').comp f := by
  unfold discreteRes
  rw [← PLRing.Hom.comp_assoc, Hom.res_red]
  rfl

@[simp] lemma discreteLift_res (f : P.Hom T.src) (hd hl) :
    (discreteLift f hd hl).res.comp (discreteRes P hp hc) = T.red.comp f := by
  unfold discreteRes
  rw [← PLRing.Hom.comp_assoc, Hom.res_red]
  rfl

/-! ## Adjunction with residue -/

/-- A residue map as dg ring map. -/
def toOnly {R : Type*} [CommRing R] (f : T.res.A →+* R) :
    T.toCDGA.Hom (CDGA.only R) where
  f := f.comp T.redTotal
  map_mem {i x} hx := (GA.mem_only_deg R (f (T.redTotal x)) i).mpr
    (or_iff_not_imp_left.mpr fun hi => by rw [T.redTotal_deg hi hx, map_zero])
  map_sign x := show f _ = f _ by rw [redTotal_sign]
  map_d x := show f _ = 0 by rw [redTotal_d, map_zero]

def toOnlyFrame {R : Type*} [CommRing R] (f : T.res.A →+* R) :
    T.toFrame.Hom (PDFil.trivial R).onlyFrame where
  toCDGA := toOnly f
  map_F := by
    rintro (_|i) x hx
    · simp
    · change f (T.redTotal x) ∈ _
      rw [T.redTotal_zero.mpr (T.F_anti (Nat.succ_pos i) hx), map_zero]
      exact zero_mem _
  map_dpow := PDFil.map_dpow_of_zero T.toPDFil (PDFil.trivial R).onlyFrame.toPDFil _
    (fun x hx => GA.Piece.ext (by
      change f (T.redTotal (x : T)) = 0
      rw [T.redTotal_deg0, T.red_zero.mpr hx, map_zero]))

@[simp] lemma toOnlyFrame_toCDGA {R : Type*} [CommRing R] (f : T.res.A →+* R) :
    (toOnlyFrame f).toCDGA = toOnly f := rfl

@[simp] lemma toOnly_f {R : Type*} [CommRing R] (f : T.res.A →+* R) :
    (toOnly f).f = f.comp T.redTotal := rfl

/-- Promote a residue map to a tray map. -/
def toDiscrete (f : T.res.Hom P) : T.Hom (discrete P hp hc) where
  toFrame := toOnlyFrame f.ring
  log := {
    map := (f.comp T.red).map
    comm m := GA.Piece.ext (by
      change P.α ((f.comp T.red).map m) = f.ring (T.redTotal (T.log.α m))
      rw [redTotal_deg0]
      exact (f.comp T.red).comm m)
  }
  map_dlog m := by
    change f.ring (T.redTotal _) = 0
    rw [T.redTotal_zero.mpr (T.dlog_mem_F m), map_zero]

section
variable (f : T.res.Hom P)

@[simp] lemma toDiscrete_toFrame :
    (toDiscrete (hp := hp) (hc := hc) f).toFrame = toOnlyFrame f.ring := rfl

@[simp] lemma toDiscrete_map :
    (toDiscrete (hp := hp) (hc := hc) f).map = f.map.comp T.redM := rfl

@[simp] lemma toDiscrete_src :
    (toDiscrete f).src = (discreteSrc P hp hc).comp (f.comp T.red) :=
  PLRing.Hom.ext (RingHom.ext fun x => GA.Piece.ext (congrArg f.ring (T.redTotal_deg0 x))) rfl

@[simp] lemma toDiscrete_res :
    (toDiscrete f).res = (discreteRes P hp hc).comp f := by
  apply T.res_ext
  rw [Hom.res_red, toDiscrete_src]
  rfl

end

/-- At level 1, maps in are determined by residue. -/
lemma ext_res (h : S.At 1) {φ ψ : T.Hom S} (e : φ.res = ψ.res) : φ = ψ := by
  refine Hom.ext (fun x => ?_) (fun m => ?_)
  · rw [← sub_eq_zero]
    refine h.eq_zero (i := 1) le_rfl (S.redTotal_eq.mp ?_)
    rw [← Hom.res_redTotal, ← Hom.res_redTotal, e]
  · apply (S.red_isIso (J_eq_bot_of_at h)).map_bijective.injective
    rw [← Hom.res_red_map, ← Hom.res_red_map, e]

lemma toDiscrete_unique {φ : T.Hom (discrete P hp hc)} {f : T.res.Hom P}
    (e : φ.res = (discreteRes P hp hc).comp f) : φ = toDiscrete f :=
  ext_res (discrete_at P hp hc) (e.trans (toDiscrete_res f).symm)

/-- Residue adjunction. -/
def discreteAdj : T.res.Hom P ≃ T.Hom (discrete P hp hc) where
  toFun := toDiscrete
  invFun φ := ((discreteRes P hp hc).symm (discreteRes_isIso ..)).comp φ.res
  left_inv f := by
    dsimp only
    rw [toDiscrete_res, ← PLRing.Hom.comp_assoc, PLRing.Hom.symm_comp, PLRing.Hom.id_comp]
  right_inv φ := (toDiscrete_unique
    (by rw [← PLRing.Hom.comp_assoc, PLRing.Hom.comp_symm, PLRing.Hom.id_comp])).symm

lemma toDiscrete_comp (φ : T.Hom S) (f : S.res.Hom P) :
    (toDiscrete (hp := hp) (hc := hc) f).comp φ = toDiscrete (f.comp φ.res) :=
  toDiscrete_unique (by rw [Hom.comp_res, toDiscrete_res, PLRing.Hom.comp_assoc])

lemma discreteMap_toDiscrete (g : P.Hom Q) (f : T.res.Hom P) :
    (discreteMap (hp := hp) (hc := hc) (hq := hq) (hc' := hc') g).comp (toDiscrete f)
      = toDiscrete (g.comp f) :=
  toDiscrete_unique (by
    rw [Hom.comp_res, toDiscrete_res, ← PLRing.Hom.comp_assoc, discreteMap_res,
      PLRing.Hom.comp_assoc])

lemma discreteMap_isIso {f : P.Hom Q} (h : f.IsIso) :
    (discreteMap (hp := hp) (hc := hc) (hq := hq) (hc' := hc') f).IsIso :=
  Hom.isIso (σ := discreteMap (f.symm h))
    (by rw [← discreteMap_comp, PLRing.Hom.symm_comp, discreteMap_id])
    (by rw [← discreteMap_comp, PLRing.Hom.comp_symm, discreteMap_id])
end

section
variable {T : Tray}

lemma Frame.At.d_zero {T : Frame} (h : T.At 1) : T.d = 0 :=
  AddMonoidHom.ext fun x => h.eq_zero le_rfl (T.d_mem_F_one x)

lemma Frame.At.dlog_zero (h : T.At 1) (m : T.log.M) : T.dlog m = 0 :=
  h.eq_zero le_rfl (T.dlog_mem_F m)

/-- Unit of the residue adjunction. -/
def discreteUnit (T : Tray) : T.Hom (discrete T.res T.res_isLog T.res_cancel) :=
  toDiscrete (.id T.res)

@[simp] lemma discreteUnit_res :
    T.discreteUnit.res = discreteRes T.res T.res_isLog T.res_cancel :=
  toDiscrete_res (.id T.res)

lemma discreteUnit_isIso (h : T.At 1) : T.discreteUnit.IsIso := by
  let e := T.red_isIso (J_eq_bot_of_at h)
  let σ : (discrete T.res T.res_isLog T.res_cancel).Hom T :=
    discreteLift (T.red.symm e) (by simp [h.d_zero]) (fun _ => h.dlog_zero _)
  have hl : σ.comp T.discreteUnit = .id T :=
    ext_res h (by
      rw [Hom.comp_res, discreteUnit_res]
      unfold σ
      rw [discreteLift_res, PLRing.Hom.comp_symm, Hom.id_res])
  refine Hom.isIso hl (ext_res (discrete_at _ _ _) ?_)
  have hi : T.discreteUnit.res.IsIso := by rw [discreteUnit_res]; exact discreteRes_isIso ..
  apply hi.cancel_right.mp
  rw [← Hom.comp_res, Hom.comp_assoc, hl, Hom.comp_id, Hom.id_res, PLRing.Hom.id_comp]

end

/-! ## Discrete tray with unit log structure -/

section
variable (R : Type*) [CommRing R]

/-- A ring as discrete tray with trivial log structure. -/
abbrev basic : Tray :=
  discrete (Prelog.units R).bundle (Prelog.units_isLog R) (by
    change IsCancelMul Rˣ; infer_instance)

lemma basic_at : (basic R).At 1 := discrete_at _ _ _

abbrev basicSrc : (Prelog.units R).bundle.Hom (basic R).src := discreteSrc ..

abbrev basicRes : (Prelog.units R).bundle.Hom (basic R).res := discreteRes ..

lemma basicSrc_isIso : (basicSrc R).IsIso := discreteSrc_isIso ..

lemma basicRes_isIso : (basicRes R).IsIso := discreteRes_isIso ..

/-- Residue ring identification. -/
def basicRing : R ≃+* (basic R).res.A :=
  (basicRes R).ringEquiv (basicRes_isIso R)

lemma basicRing_apply (x) : basicRing R x = (basicRes R).ring x := rfl

/-- Degree-zero identification. -/
abbrev basicEquiv : R ≃+* (basic R).deg0 :=
  (PDFil.trivial R).onlyEquiv

lemma red_basicEquiv (x) :
    (basic R).red0 (basicEquiv R x) = basicRing R x := rfl

lemma basic_unit (m : (basic R).log.M) : IsUnit ((basic R).log.α m) :=
  (show Rˣ from m).isUnit.map (basicEquiv R)

lemma basic_res_unit (m : (basic R).res.M) : IsUnit ((basic R).res.α m) := by
  obtain ⟨m, rfl⟩ := (basic R).red_map_surjective m
  rw [(basic R).red.comm]
  exact (basic_unit R m).map (basic R).red0

variable {R} {S : Type*} [CommRing S] {T : Tray}

/-- Functoriality. -/
abbrev basicMap (f : R →+* S) : (basic R).Hom (basic S) :=
  discreteMap (Prelog.unitsMap f).bundle

lemma basicMap_f (f : R →+* S) : (basicMap f).f = f := rfl

lemma basicMap_equiv (f : R →+* S) (x) :
    (basicMap f).f0 (basicEquiv R x) = basicEquiv S (f x) := rfl

lemma basicMap_ring (f : R →+* S) (x) :
    (basicMap f).res.ring (basicRing R x) = basicRing S (f x) :=
  (basicMap f).res_red_ring (basicEquiv R x)

lemma basic_ext {φ ψ : (basic R).Hom T}
    (e : ∀ x : R, φ.f x = ψ.f x) : φ = ψ :=
  Hom.ext e fun m =>
    T.isLog.inj (by rw [φ.comm]; exact (basic_unit R m).map φ.f0)
      (by rw [φ.comm, ψ.comm]; exact GA.Piece.ext (e _))

/-- Map out, given ring map into horizontal elements. -/
def basicLift (f : R →+* T.deg0) (hd : ∀ x, T.d (f x) = 0) :
    (basic R).Hom T :=
  discreteLift (Prelog.unitsHom T.isLog f).bundle hd (by
    intro m
    change T.dlog (T.isLog.unit (Units.map f m)) = 0
    rw [dlog_unit, CDGA.dlogUnit]
    change _ • T.d (f m) = 0
    rw [hd, smul_zero])

lemma basicLift_f (f : R →+* T.deg0) (hd) (x : R) : (basicLift f hd).f x = f x := rfl

lemma basicLift_equiv (f : R →+* T.deg0) (hd) (x) :
    (basicLift f hd).f0 (basicEquiv R x) = f x := rfl

lemma basicLift_map (f : R →+* T.deg0) (hd) (m : Rˣ) :
    (basicLift f hd).map m = T.isLog.unit (Units.map f m) := rfl

/-- Underlying map into constants. -/
def Hom.basicConstants (φ : (basic R).Hom T) : R →+* T.constants :=
  (φ.f0.comp (basicEquiv R).toRingHom).codRestrict T.constants fun x =>
    T.mem_constants.mpr ((φ.map_d x).symm.trans (map_zero _))

lemma Hom.basicConstants_apply (φ : (basic R).Hom T) (x : R) :
    (φ.basicConstants x : T.deg0) = φ.f0 (basicEquiv R x) := rfl

def basicAdj : (R →+* T.constants) ≃ (basic R).Hom T where
  toFun f := basicLift (T.constants.subtype.comp f) fun x =>
    T.mem_constants.mp (f x).property
  invFun := Hom.basicConstants
  left_inv _ := rfl
  right_inv _ := basic_ext fun _ => rfl

variable {P : PLRing}

lemma basicRes_ext (hp : P.log.IsLog) {f g : (basic R).res.Hom P}
    (e : ∀ x, f.ring (basicRing R x) = g.ring (basicRing R x)) : f = g := by
  have t : f.ring = g.ring := RingHom.ext fun x => by
    obtain ⟨x, rfl⟩ := (basicRing R).surjective x
    exact e x
  exact PLRing.Hom.ext t (MonoidHom.ext fun m =>
    hp.inj (by rw [f.comm]; exact (basic_res_unit R m).map f.ring)
      (by rw [f.comm, g.comm, t]))

/-- Map from residue of basic, given ring map to a log ring. -/
def basicResLift (hp : P.log.IsLog) (f : R →+* P.A) : (basic R).res.Hom P :=
  (Prelog.unitsHom hp f).bundle.comp ((basicRes R).symm (basicRes_isIso R))

lemma basicResLift_comp (hp : P.log.IsLog) (f : R →+* P.A) :
    (basicResLift hp f).comp (basicRes R) = (Prelog.unitsHom hp f).bundle := by
  rw [basicResLift, PLRing.Hom.comp_assoc, PLRing.Hom.symm_comp, PLRing.Hom.comp_id]

@[simp] lemma basicResLift_ring (hp : P.log.IsLog) (f : R →+* P.A) (x) :
    (basicResLift hp f).ring (basicRing R x) = f x :=
  PLRing.Hom.congr_ring (basicResLift_comp hp f) x

lemma basicResLift_natural {Q : PLRing} (hp : P.log.IsLog) (hq : Q.log.IsLog)
    {f : R →+* P.A} {g : S →+* Q.A} {a : R →+* S} {b : P.Hom Q}
    (e : ∀ x, b.ring (f x) = g (a x)) :
    b.comp (basicResLift hp f) = (basicResLift hq g).comp (basicMap a).res := by
  apply basicRes_ext hq
  intro x
  rw [PLRing.Hom.comp_ring, PLRing.Hom.comp_ring, RingHom.comp_apply, RingHom.comp_apply,
    basicResLift_ring, basicMap_ring, basicResLift_ring]
  exact e x

end
end OAI.NumberTheory.Transcendence.Tray
