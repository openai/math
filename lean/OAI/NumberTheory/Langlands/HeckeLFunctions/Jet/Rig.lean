module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.SurfaceH
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationMap
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-!
# Vertical geometry for the jet proof

Scene geometry: products of various numbers of legs, with one leg
active. Cohomology compares as we add passive legs. We'll use
an extra passive leg for jetting on a diagonal with the active leg
(after jetting, the active leg will effectively drop out; we'll
redeploy that extra leg in its place).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve Vertical Tower
variable [Serre.Available.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas} [A.Valid]
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}

abbrev prime : Nat.Primes := ⟨2, Nat.prime_two⟩
abbrev other : Nat.Primes := ⟨3, Nat.prime_three⟩

def tape (A : T.Atlas) [A.Valid] : CohomTape B.R.N where
  T hw := A.wire hw.le
  rad p _ _ hu hv := A.rad p hu.le hv.le

/-- Inclusion of axes. -/
abbrev incl (e : I ↪ J) (he : e x = y) : Move T x y :=
  ⟨e, he, 1⟩

/-- Fix simultaneous scenes and cohomology for the full-level,
negative-vertical geometry. -/
structure Rig (A : T.Atlas) [A.Valid] where
  family : Family T
  good : family.Good
  cohom {I : Type} [Finite I] (x : I) : A.Cohom (family.cat x .full .loss).seat
  claims {I : Type} [Finite I] (x : I) : (family.cat x .full .loss).Claims (cohom x)
  compare {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
      {e : I ↪ J} {he : e x = y} {f} :
    let U := family.cat x .full .loss
    let V := family.cat y .full .loss
    U.Tracks V le_rfl le_rfl (incl e he) f →
    ∀ c : Seat.Change U.seat V.seat f, U.Matches V.toScreen (cohom x) (cohom y) c

namespace Rig

theorem exists_rig [A.Unit] (h : SurfaceTheorem T) (s : Simultaneous T) :
    Nonempty (Rig A) := by
  obtain ⟨D,d⟩ := h.1
  obtain ⟨c,h,m⟩ := s A D d
  exact ⟨⟨D,d,fun x => c x .full, fun x => h x .full, m _ _ rfl⟩⟩

variable (D : Rig A)
  {S : Scope B.R.N} {R R' : Arith} {P : S.Paint R}

abbrev scene (x : I) := D.family.cat x .full .loss

abbrev Tracks (m : Move T x y) (f) :=
  (D.scene x).Tracks (D.scene y) le_rfl le_rfl m f

theorem ok (x : I) : (D.scene x).Good := (D.good.scene x _ _).good

theorem geo (x : I) : (D.cohom x).Geometry prime other :=
  (D.claims x).correct.geometry (by decide)

/-- The paint uses old geometry, before adjoining a fresh axis.
Record how to read it in the scene; in the multiaxis case
the paint and scene use literally the same arithmetic.
The lens is the identification of scope cuts with prod cuts. -/
structure Aim (x : I) (P : S.Paint R) where
  map : BasedMap P.F (D.scene x).F
  capacity w V : (D.scene x).R.capacity w (map.c V) = R.capacity w V
  lens : S.sys.Emb (T.prod I)
  whole : lens.Surjective
  cut {X} (p : S.Cut X) :
    (D.scene x).see (map.cut (P.chip p)) = lens p
  hue {X} (p : S.Cut X) : P.hue p = T.d x (lens p)

abbrev site (x : I) (f : BasedMap P.F (D.scene x).F)
    (c : ∀ w V, (D.scene x).R.capacity w (f.c V) = R.capacity w V) :
    Site P (tape A) where
  U := (D.scene x).R
  coherent := (D.ok x).coherent
  wire := (D.scene x).F
  F := f
  s := (D.scene x).seat
  c := D.cohom x
  capacity := c
  seat := (D.geo x).seat
  complete := (D.geo x).complete
  good := (D.geo x).good
  rr := (D.geo x).rr

abbrev Aim.origin {D : Rig A} (a : D.Aim x P) : Site P (tape A) :=
  D.site x a.map a.capacity

omit [Serre.Available] in
theorem map_tors (f : Map R R') (X) [IsTorsion X] : IsTorsion (f.c X) :=
  R'.rk_eq_zero.mp ((R'.rank_iso (f.fiber.app X)).trans ((f.rank_eq _).trans (IsTorsion.rk_eq X)))

omit [Serre.Available] in
theorem cap_strong [R.Coherent] [R'.Coherent] {f : Map R R'} (h : f.Strong) (w X) :
    R'.capacity w (f.c X) = R.capacity w X := by
  let M := Bundle.of (R.tors X).quot
  have := map_tors f (R.tors X).obj
  rw [R'.capacity_torsion_short _ (f.exactC (R.tors X).short),
    R.capacity_torsion_short _ (R.tors X).short, f.deg_eq]
  congr 1
  change R'.capacity w (f.bundle M).obj = R.capacity w M.obj
  rw [Bundle.capacity_eq_dPlus, Bundle.capacity_eq_dPlus, h.dPlus]

variable (e : I ↪ J) (he : e x = y)

theorem can_raise :
    ∃ f : BasedMap (D.scene x).F (D.scene y).F,
      D.Tracks (incl e he) f.toBasedTMap ∧ f.CutExact ∧ f.Strong :=
  (D.good.lifts _ _ _).strong rfl

def raise := (can_raise D e he).choose

theorem tracks : D.Tracks (incl e he) (D.raise e he).toBasedTMap :=
  (can_raise D e he).choose_spec.1

theorem see {X} (p : ((D.scene x).bundle X).Cut) :
    (D.scene y).see ((D.raise e he).cut p) = T.reindex e ((D.scene x).see p) := by
  refine ((D.tracks e he).cut p).trans ?_
  rw [Move.emb_eq]
  change T.reindex e (T.act 1 _) = _
  rw [T.act_one]
  rfl

def change : Seat.Change (D.scene x).seat (D.scene y).seat (D.raise e he).toBasedTMap :=
  ((D.good.lifts _ _ _).horizontal (D.tracks e he)).some

theorem cap_raise (w X) :
    (D.scene y).R.capacity w ((D.raise e he).c X) = (D.scene x).R.capacity w X := by
  have := (D.ok x).coherent
  have := (D.ok y).coherent
  exact cap_strong (can_raise D e he).choose_spec.2.2 w X

/-- Adjoin one axis; keep the active axis active. -/
abbrev add (I : Type) : I ↪ Option I := ⟨some, fun _ _ => Option.some.inj⟩

abbrev fresh (x : I) := D.raise (add I) (x := x) (y := some x) rfl

namespace Aim
variable {D} (a : D.Aim x P)

abbrev plus : Site P (tape A) :=
  D.site (some x) (a.map.seq (D.fresh x))
    (fun _ _ => (D.cap_raise (x := x) (add I) rfl _ _).trans (a.capacity ..))

theorem adds : a.origin.Adds a.plus :=
  ⟨⟨_, D.change (add I) rfl, (D.compare (D.tracks (add I) rfl) _).some⟩, ⟨AI.refl _⟩⟩

end Aim

end Rig

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
