module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkSpark
public import OAI.NumberTheory.Transcendence.Geo.Topos.Pull
public import OAI.NumberTheory.Transcendence.Geo.Topos.CxShConst
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom
public import OAI.NumberTheory.Transcendence.Geo.TopSite.ProperExcision

/-!
# A coherent detector

Given a map `h : L → O` of sheaves, invertible off a closed subspace D
of P, we can "divide by h" a class in (P,D). Given an integral
cohomology class on D, do this to its boundary. We thus get a
class on P with coefficients in L. This natural transformation,
the detector, will be used in holomorphic families.

Also here, we prove the recursive nonvanishing criterion for detectors
of shell classes.
-/

@[expose] public section
noncomputable section

open Topology Function

namespace OAI.NumberTheory.Transcendence.MumfordTate.M
open Betti Cx

namespace Detector

variable {P D P' D' P'' D'' : Type}
  [TopologicalSpace P] [TopologicalSpace D]
  [TopologicalSpace P'] [TopologicalSpace D']
  [TopologicalSpace P''] [TopologicalSpace D'']

/-! ## Relative cohomology maps -/

structure Span (P D : Type) [TopologicalSpace P] [TopologicalSpace D] where
  total : CxSh.{0,0} (TopSite P)
  part : CxSh.{0,0} (TopSite D)
  t : total.Arrow part
  pull : t.IsPull

namespace Span

variable {A : Span P D} {B : Span P' D'} {C : Span P'' D''}

structure To (A : Span P D) (B : Span P' D') where
  l : A.total.Arrow B.total
  r : A.part.Arrow B.part
  sq : B.t.comp l = r.comp A.t

abbrev rel (A : Span P D) (n : ℤ) := (fiber A.t.rg).H n

abbrev forget (A : Span P D) (n : ℤ) := (fiber.π A.t.rg).H n
abbrev δ (A : Span P D) {n j : ℤ} (e : n+1=j) := fiber.δ A.t.rg e

namespace To

variable (f : A.To B)

lemma ext {f f' : A.To B} (hl : f.l = f'.l) (hr : f.r.base = f'.r.base) : f = f' := by
  have := A.pull.cancel hr (by rw [← f.sq, ← f'.sq, hl])
  cases f; cases f'; congr

lemma rg : B.t.rg.comp f.l.rg = f.r.rg.comp A.t.rg := by
  rw [← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp, f.sq]

def map (n : ℤ) : A.rel n →+ B.rel n :=
  (fiber.map _ _ f.rg).H n

lemma forget_map {n} (x : A.rel n) :
    B.forget n (f.map n x) = f.l.rg.H n (A.forget n x) :=
  Shell.Hsq (fiber.π_map _ _ f.rg) x

lemma map_δ {n j : ℤ} (e : n+1=j) (x) :
    f.map j (A.δ e x) = B.δ e (f.r.rg.H n x) :=
  (fiber.naturality _ _ f.rg e x).symm

@[implicit_reducible]
def comp (g : B.To C) (f : A.To B) : A.To C where
  l := g.l.comp f.l
  r := g.r.comp f.r
  sq := by rw [← CxSh.Arrow.comp_assoc, g.sq, CxSh.Arrow.comp_assoc, f.sq,
    CxSh.Arrow.comp_assoc]

lemma map_comp (g : B.To C) (f : A.To B) {n} (x : A.rel n) :
    (g.comp f).map n x = g.map n (f.map n x) := by
  simp only [map, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, fiber.map_comp,
    comp, CxSh.Arrow.rg_comp]

@[implicit_reducible]
def lift (l : A.total.Arrow B.total) (g : C(D', D))
    (hg : l.base.comp B.t.base = A.t.base.comp (TopSite.map g)) :
    A.To B where
  l := l
  r := A.pull.factor (B.t.comp l) _ hg
  sq := (A.pull.factor_comp ..).symm

end To
end Span

abbrev Sheaf (P : Type) [TopologicalSpace P] := AbSh.{0,0} (TopSite P)
abbrev Ring (P : Type) [TopologicalSpace P] := RingSh.{0,0} (TopSite P)

variable {i : C(D, P)} {j : C(D', P')}
  {L M : Sheaf P} {R : Ring P} {R' : Ring P'}
  {n m : ℤ}

abbrev gm (i : C(D, P)) := TopSite.map i
abbrev onD (i : C(D, P)) (L : Sheaf P) := (gm i).pullAb L
abbrev ring (i : C(D, P)) (R : Ring P) := (gm i).pullRing R
abbrev atMap (i : C(D, P)) (h : L.Hom M) : (onD i L).Hom (onD i M) :=
  (gm i).pullAbHom h

@[implicit_reducible]
def ab (i : C(D, P)) (L : Sheaf P) : Span P D :=
  ⟨L.single 0, (onD i L).single 0,
    (AbSh.Arrow.ofHom (gm i) (.id _)).single 0,
    fun _ _ => bijective_id⟩

@[implicit_reducible]
def post (i : C(D, P)) (h : L.Hom M) : (ab i L).To (ab i M) :=
  ⟨(h.single 0).arrow, ((atMap i h).single 0).arrow,
    CxSh.Arrow.ext (TopSite.geom_ext fun _ => rfl) (fun _ => .rfl)⟩

lemma post_map_δ (i : C(D, P)) (h : L.Hom M) (e : n+1=m)
    (x : (onD i L).H n) :
    (post i h).map m ((ab i L).δ e x) =
      (ab i M).δ e ((atMap i h).H n x) := by
  rw [← AbSh.Hom.arrow_H]
  exact (post i h).map_δ _ _

structure Good (i : C(D, P)) (h : L.Hom M) : Prop where
  closed : IsClosedEmbedding i
  off : ∀ p ∉ Set.range i, Bijective (h.app p)

lemma Good.bijective {h : L.Hom M} (g : Good i h) (n : ℤ) :
    Bijective ((post i h).map n) := by
  have e : IsCart (ab i L).t.rg (h.single 0).rg
      ((atMap i h).single 0).rg (ab i M).t.rg :=
    CxSh.Arrow.closed_excision (post i h).sq.symm g.closed
      (AbSh.single.boundedBelow ..) (AbSh.single.boundedBelow ..)
      (AbSh.single.boundedBelow ..) (AbSh.single.boundedBelow ..)
      (fun _ => Hom.qiso_id) (fun _ => Hom.qiso_id)
      (fun p hp => Hom.qiso_of_bijective _ fun _ =>
        ⟨single.map_f_injective _ _ _ (g.off p hp).1,
          single.map_f_surjective _ _ _ (g.off p hp).2⟩)
  rw [← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow] at e
  exact e.qiso n

/-! ## Constant classes -/

abbrev constSh (P : Type) [TopologicalSpace P] (A : Type) [AddCommGroup A] :=
  CxSh.const (TopSite P) (single 0 A)

abbrev classes (P : Type) [TopologicalSpace P] (A : Type) [AddCommGroup A] (n : ℤ) :=
  (Shell.value (sheafTheory A) P).H n

abbrev Z (P : Type) [TopologicalSpace P] := classes P ℤ

abbrev restrict (f : C(P', P)) (n : ℤ) : Z P n →+ Z P' n :=
  (Shell.res (sheafTheory ℤ) f).H n

abbrev rat (P : Type) [TopologicalSpace P] (n : ℤ) : Z P n →+ classes P ℚ n :=
  (CxSh.Hom.const (TopSite P) (single.map 0 (Int.castAddHom ℚ))).rg.H n

lemma restrict_comp (f : C(P', P)) (g : C(P'', P')) (n : ℤ) (x) :
    restrict (f.comp g) n x = restrict g n (restrict f n x) := by
  rw [restrict, Shell.res_comp, Hom.comp_H]
  rfl

@[implicit_reducible]
def integer (i : C(D, P)) : Span P D :=
  ⟨constSh P ℤ, constSh D ℤ, .const (gm i) (.id _), fun _ _ => bijective_id⟩

@[implicit_reducible]
def square (f : C(P', P)) (g : C(D', D)) (e : ∀ y, f (j y) = i (g y)) :
    (integer i).To (integer j) :=
  ⟨.const (gm f) (.id _), .const (gm g) (.id _),
    CxSh.Arrow.ext (TopSite.geom_ext e) (fun _ => .rfl)⟩

def unitArrow (R : Ring P) : (constSh P ℤ).Arrow (R.toAbSh.single 0) :=
  let u : (AbSh.const (TopSite P) ℤ).Hom R.toAbSh :=
    ⟨fun p => Int.castAddHom (R p),
      Sheets.map_from_const (fun n U => R.sheets.good_intCast U n)⟩
  (u.constSingle 0).arrow

def realize (R : Ring P) (n : ℤ) : Z P n →+ R.toAbSh.H n :=
  (unitArrow R).rg.H n

lemma realize_ne {x : Z P n} (s : ℚ →+* R.Sections) (h : realize R n x ≠ 0) :
    rat P n x ≠ 0 := by
  let u : (AbSh.const (TopSite P) ℚ).Hom R.toAbSh :=
    ⟨fun p => ((R.eval _ p ()).comp s).toAddMonoidHom,
      Sheets.map_from_const (fun q => (s q).isGlobal)⟩
  have e : unitArrow R = (u.constSingle 0).arrow.comp
      (CxSh.Hom.const _ (single.map 0 (Int.castAddHom ℚ))).arrow :=
    CxSh.Arrow.ext (TopSite.geom_ext fun _ => rfl)
      (fun p => heq_of_eq (Hom.ext fun _ y =>
        Cx.single.ext (map_intCast ((R.eval _ p ()).comp s) (Cx.single.val y)).symm))
  intro he
  apply h
  rw [realize, e, CxSh.Arrow.rg_comp, Hom.comp_H, AddMonoidHom.comp_apply,
    CxSh.Hom.rg_arrow]
  rw [CxSh.Hom.rg_arrow]
  rw [show _ = _ from he, map_zero]

@[implicit_reducible]
def unit (i : C(D, P)) (R : Ring P) : (integer i).To (ab i R.toAbSh) :=
  ⟨unitArrow R, unitArrow (ring i R),
    CxSh.Arrow.ext (TopSite.geom_ext fun _ => rfl) (fun _ => .rfl)⟩

variable {h : L.Hom R.toAbSh}

namespace Good

def lift (k : Good i h) (n : ℤ) :
    (integer i).rel n →+ (ab i L).rel n :=
  (AddEquiv.ofBijective _ (k.bijective n)).symm.toAddMonoidHom.comp
    ((unit i R).map n)

def fraction (k : Good i h) (n : ℤ) :
    (integer i).rel n →+ L.H n :=
  ((ab i L).forget n).comp (k.lift n)

/-- Detector of a constant class on D. -/
def detector (k : Good i h) (e : n+1=m) : Z D n →+ L.H m :=
  (k.fraction m).comp ((integer i).δ e)

lemma map_lift (k : Good i h) (x : (integer i).rel n) :
    (post i h).map n (k.lift n x) = (unit i R).map n x :=
  (AddEquiv.ofBijective _ (k.bijective n)).apply_symm_apply _

lemma fraction_value (k : Good i h) (x : (integer i).rel n) :
    h.H n (k.fraction n x) = realize R n ((integer i).forget n x) := by
  have := (post i h).forget_map (k.lift n x)
  rw [k.map_lift, (unit i R).forget_map] at this
  rw [← AbSh.Hom.arrow_H]
  exact this.symm

lemma detector_ne (k : Good i h) (e : n+1=m) (s : ℚ →+* R.Sections) {x : Z D n}
    (hx : k.detector e x ≠ 0) : rat D n x ≠ 0 := by
  refine realize_ne ((RingSh.Map.pull (gm i) R).sections.comp s) ?_
  intro he
  apply hx
  rw [detector, AddMonoidHom.comp_apply, fraction, AddMonoidHom.comp_apply]
  refine (congrArg _ ?_).trans (map_zero _)
  apply (k.bijective _).1
  rw [map_lift, Span.To.map_δ, map_zero]
  exact (congrArg ((ab i R.toAbSh).δ e) he).trans (map_zero _)

end Good

/-! ## Naturality -/

abbrev Along (f : C(P', P)) (L : Sheaf P) (L' : Sheaf P') :=
  (onD f L).Hom L'

variable {L' : Sheaf P'} {f : C(P', P)}

abbrev arrow (l : Along f L L') := AbSh.Arrow.ofHom (gm f) l

abbrev ringAlong (ρ : RingSh.Map (gm f) R R') : Along f R.toAbSh R'.toAbSh :=
  ρ.toHom.toAbSh

lemma unit_naturality (ρ : RingSh.Map (gm f) R R') :
    ((arrow (ringAlong ρ)).single 0).comp (unitArrow R) =
      (unitArrow R').comp (CxSh.Arrow.const (gm f) (.id _)) :=
  CxSh.Arrow.ext (TopSite.geom_ext fun _ => rfl)
    (fun p => heq_of_eq (Hom.ext fun _ x =>
      Cx.single.ext (map_intCast (ρ p) (Cx.single.val x))))

@[implicit_reducible]
def relative (l : Along f L L') (g : C(D', D)) (e : ∀ y, f (j y) = i (g y)) :
    (ab i L).To (ab j L') :=
  .lift ((arrow l).single 0) g (TopSite.geom_ext e)

variable {h' : L'.Hom R'.toAbSh}

def Square (h : L.Hom R.toAbSh) (h' : L'.Hom R'.toAbSh)
    (ρ : RingSh.Map (gm f) R R') (l : Along f L L') : Prop :=
  ∀ p x, ρ p (h.app (f p) x) = h'.app p (l.app p x)

variable {ρ : RingSh.Map (gm f) R R'} {l : Along f L L'}

lemma Square.map_fraction (sq : Square h h' ρ l)
    (k : Good i h) (k' : Good j h') (g : C(D', D))
    (e : ∀ y, f (j y) = i (g y)) (x : (integer i).rel n) :
    (arrow l).H n (k.fraction n x) =
      k'.fraction n ((square f g e).map n x) := by
  have eq : (relative l g e).map n (k.lift n x) =
      k'.lift n ((square f g e).map n x) := by
    have e₁ : (relative (ringAlong ρ) g e).comp (unit i R) =
        (unit j R').comp (square f g e) :=
      Span.To.ext (unit_naturality ρ) (TopSite.geom_ext fun _ => rfl)
    have e₂ : (relative (ringAlong ρ) g e).comp (post i h) =
        (post j h').comp (relative l g e) :=
      Span.To.ext (CxSh.Arrow.ext (TopSite.geom_ext fun _ => rfl)
          (fun p => heq_of_eq (Hom.ext fun _ y => single.ext (sq p (single.val y)))))
        (TopSite.geom_ext fun _ => rfl)
    apply (k'.bijective n).1
    rw [k'.map_lift, ← Span.To.map_comp, ← e₂, Span.To.map_comp, k.map_lift,
      ← Span.To.map_comp, e₁, Span.To.map_comp]
  refine ((relative l g e).forget_map (k.lift n x)).symm.trans ?_
  rw [eq]
  rfl

theorem Square.map_detector (sq : Square h h' ρ l)
    (k : Good i h) (k' : Good j h') (g : C(D', D))
    (e : ∀ y, f (j y) = i (g y)) (b : n+1=m) (x : Z D n) :
    (arrow l).H m (k.detector b x) = k'.detector b (restrict g n x) := by
  rw [Good.detector, AddMonoidHom.comp_apply, sq.map_fraction k k' g e,
      Span.To.map_δ]
  rfl

/-! ## Factorization test

Suppose h = u ⋅ s. Assume M (the line for u) has vanishing global cohomology.
Suppose the detector on α vanishes, and β is a class in M on D
with u ⋅ β = α in O. Then β is divisible by s.
-/

lemma Span.δ_injective (A : Span P D)
    (b : n+1=m) (v : Subsingleton (A.total.Rsections.H n)) :
    Injective (A.δ b) :=
  inj_of_exact_zero ((fiber.les _).right b) v

lemma Good.represent (k : Good i h) (b : n+1=m) (α : Z D n)
    (z : k.detector b α = 0) :
    ∃ η : (onD i L).H n,
      (ab i R.toAbSh).δ b ((atMap i h).H n η) =
        (ab i R.toAbSh).δ b (realize (ring i R) n α) := by
  obtain ⟨η,e⟩ : ∃ η : (onD i L).H n,
      (ab i L).δ b η = k.lift m ((integer i).δ b α) :=
    ((fiber.les (ab i L).t.rg).left b _).mp z
  use η
  rw [← post_map_δ, e, k.map_lift, Span.To.map_δ]
  rfl

lemma Good.factor (k : Good i h) (b : n+1=m)
    (s : L.Hom M) {u : M.Hom R.toAbSh} (good : Good i u)
    (eq : u.comp s = h)
    (v : Subsingleton (M.H n)) (α : Z D n)
    (z : k.detector b α = 0)
    (β : (onD i M).H n) (val : (atMap i u).H n β = realize (ring i R) n α) :
    β ∈ Set.range ((atMap i s).H n) := by
  obtain ⟨η,e⟩ := k.represent b α z
  refine ⟨η, ?_⟩
  apply (ab i M).δ_injective b v
  apply (good.bijective m).1
  rw [post_map_δ, post_map_δ, val, ← AddMonoidHom.comp_apply ((atMap i u).H n),
    ← AbSh.Hom.comp_H]
  rw [show (atMap i u).comp (atMap i s) = atMap i h from congrArg (atMap i) eq]
  exact e

lemma killed {a : L.Hom M} {c : Along f M L'}
    (kill : ∀ p x, c.app p (a.app (f p) x) = 0)
    {β : M.H n} (hβ : β ∈ Set.range (a.H n)) :
    (arrow c).H n β = 0 := by
  have e : (arrow c).comp a.arrow =
      (0 : L'.Hom L').arrow.comp ((arrow c).comp a.arrow) :=
    AbSh.Arrow.ext (TopSite.geom_ext fun _ => rfl)
      (fun p => heq_of_eq (AddMonoidHom.ext (kill p)))
  obtain ⟨x,rfl⟩ := hβ
  rw [← AbSh.Hom.arrow_H, ← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H,
    e, AbSh.Arrow.comp_H, AbSh.Hom.arrow_H, AbSh.Hom.zero_H]
  rfl

lemma realize_seed (p : P) (ne : (1 : R p) ≠ 0) :
    realize R 0 (restrict (Shell.stop P) 0 (CubeShell.seed ℤ)) ≠ 0 := by
  let u := (unitArrow R).comp
    (CxSh.Arrow.const (gm (Shell.stop P)) (.id _))
  let a := (single.HEquiv 0 ℤ).symm 1
  let c := coeffSection (TopSite Unit) (Cx.single 0 ℤ)
  intro h
  have z : u.rg.H 0 (CubeShell.seed ℤ) = 0 := by
    dsimp only [u]
    rw [CxSh.Arrow.rg_comp, Hom.comp_H]
    exact h
  have z' : (u.global.comp c).H 0 a = 0 := by
    apply (CxSh.intoRsections_bijective_H (AbSh.single.isGE R.toAbSh 0)).1
    rw [map_zero, ← AddMonoidHom.comp_apply, ← Hom.comp_H, ← Hom.comp_assoc,
        u.intoRsections, Hom.comp_assoc, Hom.comp_H]
    exact z
  have z'' : (single.map 0 (Int.castAddHom (R p))).H 0 a = 0 := by
    rw [show single.map 0 (Int.castAddHom (R p)) =
      ((R.toAbSh.single 0).sectionEval _ p ()).comp (u.global.comp c) from rfl,
      Hom.comp_H, AddMonoidHom.comp_apply, z', map_zero]
  dsimp only [a] at z''
  rw [single.HEquiv_symm_apply, Hom.H_cl _ (by exact rfl)] at z''
  have := congrArg (single.HEquiv 0 (R p)) z''
  rw [single.HEquiv_cl, map_zero] at this
  change (↑(1 : ℤ) : R p) = 0 at this
  exact ne (by simpa using this)

end Detector

/-! ## Shell detector recursion -/

open Detector

local instance : CenterExcision := CenterExcision.assemblyStep

variable {P D P' D' : Type}
  [TopologicalSpace P] [TopologicalSpace D]
  [TopologicalSpace P'] [TopologicalSpace D']

namespace Shell

variable {r : ℕ} (S : Shell r D)

lemma existsUnique_zeta :
    ∃! x, S.IsClass (sheafTheory ℤ) (CubeShell.seed ℤ) x :=
  S.existsUnique_class (CenterExcision.excisive ℤ) _ S.regular_true

def relZeta : (integer S.incFront).rel r := S.existsUnique_zeta.exists.choose

lemma isZeta : S.IsClass (sheafTheory ℤ) (CubeShell.seed ℤ) S.relZeta :=
  S.existsUnique_zeta.exists.choose_spec

def absZeta : Z D r := (integer S.incFront).forget r S.relZeta

lemma restrict_zeta (T : Shell r D') (f : C(D', D)) (hf : T.Maps S f) :
    restrict f r S.absZeta = T.absZeta := by
  have e : (pullRel (sheafTheory ℤ) f hf).H r S.relZeta = T.relZeta :=
    T.existsUnique_zeta.unique (S.isZeta.pullRel f hf) T.isZeta
  exact (Hsq (i := r) (abs_pullRel (sheafTheory ℤ) f hf) S.relZeta).symm.trans
    (congrArg ((integer T.incFront).forget _) e)

@[implicit_reducible]
def excSquare : (integer S.incFront).To (integer S.toLast) :=
  square S.incLast S.toFront (fun _ => rfl)

def lastZeta : (integer S.toLast).rel r :=
  S.excSquare.map r S.relZeta

lemma lastZeta_zero (S : Shell 0 D) :
    (integer S.toLast).forget 0 S.lastZeta =
      restrict (stop S.last) 0 (CubeShell.seed ℤ) := by
  have := (isClass_zero ..).mp S.isZeta
  rw [edge, Cx.Hom.comp_H] at this
  exact this

lemma lastZeta_succ (S : Shell (r+1) D) :
    S.lastZeta = (integer S.toLast).δ (rise r) S.smaller.absZeta := by
  obtain ⟨y,hy,e⟩ := (isClass_succ ..).mp S.isZeta
  rw [S.smaller.existsUnique_zeta.unique hy S.smaller.isZeta] at e
  exact e

/-- Recursion nonvanishing input: on the last face. -/
structure Face (j : C(D', P')) where
  into : C(P', S.last)
  seam : C(D', S.seam)
  sq y : into (j y) = S.toLast (seam y)

namespace Face

variable {S} {j : C(D', P')} {L' : Sheaf P'} {R' : Detector.Ring P'}
  {h' : L'.Hom R'.toAbSh}

abbrev map (t : S.Face j) := S.incLast.comp t.into

def rel (t : S.Face j) : (integer j).rel r :=
  (square _ _ t.sq).map r S.lastZeta

lemma rel_eq (t : S.Face j) :
    t.rel = (square t.map (S.toFront.comp t.seam)
      (fun y => congrArg S.incLast (t.sq y))).map r S.relZeta := by
  rw [rel, lastZeta, ← Span.To.map_comp]
  congr 2
  exact Span.To.ext (CxSh.Arrow.ext
    (TopSite.geom_ext fun _ => rfl) (fun _ => .rfl)) (TopSite.geom_ext fun _ => rfl)

lemma base {S : Shell 0 D} (t : S.Face j)
    (k : Good j h') (p : P') (ne : (1 : R' p) ≠ 0) :
    k.fraction 0 t.rel ≠ 0 := by
  have e : (integer j).forget 0 t.rel =
      restrict (stop P') 0 (CubeShell.seed ℤ) := by
    refine ((square _ _ t.sq).forget_map (n := 0) S.lastZeta).trans ?_
    rw [lastZeta_zero]
    exact (restrict_comp (stop S.last) t.into _ _).symm
  intro z
  have val := k.fraction_value (n := 0) t.rel
  rw [e,z,map_zero] at val
  exact realize_seed p ne val.symm

lemma step {S : Shell (r+1) D} (t : S.Face j)
    (k : Good j h') (T : Shell r D') (h : T.Maps S.smaller t.seam)
    (ht : k.detector (rise r) T.absZeta ≠ 0) :
    k.fraction (↑(r+1 : ℕ)) t.rel ≠ 0 := by
  have e : t.rel = (integer j).δ (rise r) T.absZeta := by
    rw [rel, lastZeta_succ, Span.To.map_δ, ← S.smaller.restrict_zeta _ _ h]
    rfl
  rw [e]
  exact ht

variable {i : C(D, P)}
  {L M : Sheaf P} {R : Detector.Ring P}
  {h : L.Hom R.toAbSh}

abbrev divide (u : M.Hom R.toAbSh) (i : C(D, P)) :
    (onD i M).Hom (ring i R).toAbSh :=
  atMap i u

private lemma pull_eq {A : (TopSite P).pt → Type} (i : C(D, P)) (f : C(P', D))
    (a : Sheets A) :
    (gm (i.comp f)).pullSheets a = (gm f).pullSheets ((gm i).pullSheets a) := by
  rw [← Geom.pull_comp]
  apply eq_of_heq
  exact (show gm (i.comp f) = (gm i).comp (gm f) from
    TopSite.geom_ext fun _ => rfl).rec
    (motive := fun g _ => HEq ((gm (i.comp f)).pullSheets a) (g.pullSheets a)) .rfl

/-- Detector recursion. -/
theorem transfer (t : S.Face j)
    (k : Good i h) (k' : Good j h')
    (s : L.Hom M) (u : M.Hom R.toAbSh)
    (whole : Good i u)
    (front : ∀ x ∉ S.front, Bijective (u.app (i x)))
    (eq : u.comp s = h)
    (v : Subsingleton (M.H r))
    (ρ : RingSh.Map (gm (i.comp t.map)) R R')
    (l : Along (i.comp t.map) M L')
    (sq : Square u h' ρ l)
    (kill : ∀ p x, l.app p (s.app (i (t.map p)) x) = 0)
    (ne : k'.fraction r t.rel ≠ 0) :
    k.detector (rise r) S.absZeta ≠ 0 := by
  have a : Good S.incFront (divide u i) :=
    ⟨S.closed_incFront, fun x hx => front x fun hm => hx ⟨⟨x,hm⟩,rfl⟩⟩
  intro z
  have inRange := k.factor (rise r) s whole eq v S.absZeta z
    (a.fraction r S.relZeta) (a.fraction_value _)
  let ρ' : RingSh.Map (gm t.map) (ring i R) R' :=
    { stalk := ρ.stalk
      good := by
        change ((gm t.map).pullSheets ((gm i).pullSheets _)).Map _ _
        rw [← pull_eq]
        exact ρ.good }
  let l' : Along t.map (onD i M) L' :=
    { app := l.app
      map := by
        change ((gm t.map).pullSheets ((gm i).pullSheets _)).Map _ _
        rw [← pull_eq]
        exact l.map }
  have sq' : Square (divide u i) h' ρ' l' := sq
  apply ne
  erw [t.rel_eq, ← sq'.map_fraction a k']
  exact killed kill inRange

end Face
end Shell
end OAI.NumberTheory.Transcendence.MumfordTate.M
