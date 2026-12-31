module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SurfaceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.PlainSurface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Plain.ScreenPlain
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.LitBy.ScreenSeat
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.ScreenModel
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatNative
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Change.SeatChangeBasic
import OAI.NumberTheory.Langlands.ResolutionLift

/-!
# SurfaceAPI via plain screens

For unary, take a singleton axis screen. Its arithmetic is definitionally the
unary resolution; its seat is native (wires alone). For product active, its
arithmetic is that of the product resolution.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Tower
open ArithmeticIntersections Arith
open scoped Ac

variable [ResolutionAPI false] [ActiveAPI]

namespace SurfaceReduction

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {J : Type} [Finite J] {y : J} {X : B.R.N}

omit [ActiveAPI] in
private theorem unary_valid (T : Tower B) :
    ((Level.full (T := T)).horiz false).Valid false :=
  ResolutionAPI.valid _ (by simp)

@[implicit_reducible] private def unary (T : Tower B) : T.Screen () :=
  Screen.fromModel () T.unaryVert (unary_valid T).full (T.axis ())

omit [ActiveAPI] in
private theorem unary_see (u : T.unary.pred X) :
    (unary T).see (T.unaryVert.cut u) = T.axis () u :=
  Screen.fromModel_see ..

omit [ResolutionAPI false] [ActiveAPI] in
private theorem unary_good (T : Tower B) : T.unarySeat.Good :=
  Seat.native_good ((Level.full (T := T)).horiz false).realize

variable (e : T.Active y)

omit [ActiveAPI] in
private theorem prod_valid : (e.res false).Valid false :=
  ResolutionAPI.valid _ (by simp)

@[implicit_reducible] private def prod : T.Screen y :=
  Screen.fromModel y (e.res false).toArithModel (prod_valid e).full (.id _)

omit [ActiveAPI] in
private theorem prod_see (u : (T.prod J).pred X) :
    (prod e).see ((e.res false).cut u) = u :=
  Screen.fromModel_see _ _ _ (.id _) _

variable [B.Valid] [T.Valid] [e.Valid]

private theorem unary_plain : (unary T).Plain where
  degree := Screen.fromModel_degree _ _ _ _ (fun _ u =>
    ((unary_valid T).d_eq u).trans (ProductLaws.d_axis () u).symm)
  full := Screen.fromModel_full _ _ _ _ (fun _ u => ProductLaws.axis_singleton () u)
  generates := (unary_valid T).generates

private theorem prod_plain : (prod e).Plain where
  degree := Screen.fromModel_degree _ _ _ _ (fun _ u =>
    ((prod_valid e).d_eq u).trans (e.d_cut u))
  full := Screen.fromModel_full _ _ _ _ (fun _ u => ⟨u, rfl⟩)
  generates := (prod_valid e).generates

private def inc (y : J) : Unit ↪ J :=
  ⟨fun _ => y, Function.injective_of_subsingleton _⟩

omit [B.Valid] [T.Valid] [e.Valid] [ActiveAPI] in
private theorem across_iff (m : BasedTMap T.unaryVert.F (e.res false).F) :
    (unary T).Across (prod e) (T.reindex (inc y)) m ↔
    T.unaryVert.Lifts (e.res false).toArithModel (T.axis y) m := by
  constructor
  · intro h X u
    apply (prod e).see_injective
    rw [prod_see, h, unary_see, T.reindex_axis]
    rfl
  · intro h X u
    obtain ⟨p, rfl⟩ := (unary_valid T).full u
    rw [h, prod_see, unary_see, T.reindex_axis]
    rfl

variable [Serre.Available.{0}] {A : T.Atlas} [A.Valid] (C : PlainSurface A)
  [BasedLiftAPI false] [BasedTestAPI] [RegularResolutionAPI]

private theorem surface {p q : Nat.Primes} (hne : p ≠ q) :
    Tower.Surface p q (C.c (unary T) unary_plain (unary_good T))
      (e.res false).toArithModel y where
  seat := by
    obtain ⟨_, _, hr⟩ := (prod_plain e).exists_litBy e
    exact hr.exists_seat
  unary := by
    obtain ⟨m, hm⟩ := (unary_plain (T := T)).lift (prod_plain e) (T.reindex (inc y))
      (fun _ u => ProductLaws.d_reindex (inc y) () u)
    exact ⟨m, (across_iff e _).mp hm⟩
  cohom {s} hs := by
    have h := C.correct (prod_plain e) hs
    refine ⟨_, h.geometry hne, ?_, ?_⟩
    · intro w hw X x hx
      apply (prod e).see_injective
      rw [prod_see]
      exact (h.sections hw _ hx).trans (congrArg _ (prod_see e x))
    · intro m hm
      let g := Seat.Change.ofNative s m.toBasedTMap (h.geometry hne).scales
      have k := C.reindex (inc y) unary_plain (prod_plain e) (unary_good T) hs m g
        ((across_iff e _).mpr hm)
      exact ⟨(h.geometry hne).scales, g.over, fun _ => rfl, k⟩

end SurfaceReduction

open SurfaceReduction in
public theorem SurfaceAPI.reduction [BasedLiftAPI false] [BasedTestAPI] [RegularResolutionAPI]
    [PlainSurfaceAPI] : SurfaceAPI where
  simultaneous {_} {B} _ _ {T} _ _ A _ _ _ _ hne := by
    obtain ⟨C⟩ := PlainSurfaceAPI.exists_plain A
    exact ⟨_, (C.correct unary_plain (unary_good T)).geometry hne, fun e _ => surface e C hne⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
