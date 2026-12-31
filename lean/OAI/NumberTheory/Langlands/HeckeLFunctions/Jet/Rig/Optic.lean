module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Change.SeatChangeBasic

/-!
# Reading along the diagonal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve Vertical Tower
variable [Serre.Available.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas} [A.Valid]
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
  {S : Scope B.R.N} {R : Arith} {P : S.Paint R}

variable (D : Rig A) {X : B.R.N}

/-- Horizontal cuts on wires are a subsystem of the product cuts. -/
def horizon (x : I) : (D.scene x).seat.wire.wireSys.Emb (T.prod I) :=
  have s := (D.geo x).seat.scales
  (D.scene x).emb.comp ((D.scene x).seat.gi.wireEmb s.exact s.len_eq)

theorem horizon_app (b : Sb ((D.scene x).seat.wire X)) :
    D.horizon x b = (D.scene x).see ((D.scene x).seat.cut b) := rfl

theorem constant (b : Sb ((D.scene x).seat.wire X)) :
    (T.const x).mem (D.horizon x b) :=
  (((D.ok x).horizon _).mp ⟨_, (D.horizon_app b).symm⟩).2

theorem horizon_change (e : I ↪ J) (he : e x = y) (b : Sb ((D.scene x).seat.wire X)) :
    D.horizon y ((D.change e he).send b) = T.reindex e (D.horizon x b) := by
  rw [horizon_app, horizon_app, Seat.Change.cut_send _ (D.geo x).seat (D.geo y).seat]
  exact D.see e he _

open Classical in
/-- Insert old axes into the fresh ones, but send the active
one to the new axis. Thus this injection misses exactly the
active axis of the fresh scene. -/
def hatch (x : I) := (add I).trans (Equiv.swap (some x) none).toEmbedding

set_option backward.isDefEq.respectTransparency.types false in
omit [Serre.Available] [Finite I] in
theorem hatch_x : hatch x x = none := by simp [hatch, add]

set_option backward.isDefEq.respectTransparency.types false in
omit [Serre.Available] [Finite I] in
theorem hatch_of_ne {i} (h : i ≠ x) : hatch x i = some i := by
  classical
  exact Equiv.swap_apply_of_ne_of_ne (fun e => h (Option.some.inj e)) (by simp)

variable [T.ProductLaws]

omit [Serre.Available] [T.ProductLaws] in
theorem twice {K : Type} [Finite K] (f : I ↪ J) (g : J ↪ K) (v : (T.prod I).pred X) :
    T.reindex g (T.reindex f v) = T.reindex (f.trans g) v := by rw [T.reindex_trans]; rfl

omit [Serre.Available] in
theorem hatch_constant {v : (T.prod I).pred X} (h : (T.const x).mem v) :
    T.reindex (hatch x) v = T.reindex (add I) v := by
  let f : {i // i ≠ x} ↪ I := ⟨_, Subtype.val_injective⟩
  obtain ⟨w,rfl⟩ := (T.reindex_iff f v).mpr (fun i ni => by
    have : i = x := by_contra fun ne => ni ⟨⟨_,ne⟩,rfl⟩
    exact this.symm ▸ h)
  have t : f.trans (hatch x) = f.trans (add I) := by ext1 i; exact hatch_of_ne i.property
  rw [twice, twice, t]

namespace Aim
variable {D} (a : D.Aim x P)

theorem range :
    (D.horizon (some x)).range ≤ ((T.reindex (hatch x)).comp a.lens).range := by
  rintro X _ ⟨b,rfl⟩
  obtain ⟨v,h⟩ := (T.reindex_iff (hatch x) (D.horizon (some x) b)).mpr (by
    rintro (_ | i) n
    · exact (n ⟨_,hatch_x⟩).elim
    have : i = x := by_contra fun ne => n ⟨_,hatch_of_ne ne⟩
    subst i; exact D.constant b)
  obtain ⟨p,rfl⟩ := a.whole v
  exact ⟨p,h⟩

def send : a.plus.s.wire.wireSys.Emb S.sys :=
  (D.horizon _).liftThrough _ a.range

theorem diagonal (b : Sb (a.plus.s.wire X)) :
    T.reindex (hatch x) (a.lens (a.send b)) = D.horizon (some x) b :=
  (D.horizon _).app_liftThrough _ a.range b

-- A clear subobject gives a horizontal one after application of F.
omit [T.ProductLaws] in
private theorem horizontal (p : S.Cut X) (c : (P.bundle X).Clear (P.chip p)) :
    ∃ b, a.plus.s.sub b = a.plus.F.sub ((P.bundle X).sat (P.chip p)) ∧
      a.plus.s.cut b = a.plus.F.cut (P.chip p) := by
  let f := a.plus.F
  let b := (P.bundle X).sat (P.chip p)
  have e : a.plus.U.deg (f.sub b).obj = 0 := by
    rw [BasedAddMap.sub, a.plus.U.deg_push_of_monic (f.ciso X).hom_monic, AF.sub,
      a.plus.U.deg_range_of_monic (f.exactC.map_monic b.incl_monic), f.deg_eq]
    exact_mod_cast c.asRat.d_eq.symm.trans c
  obtain ⟨q, h⟩ := a.plus.seat.exists_sub e
  refine ⟨q, h, ?_⟩
  rw [← a.plus.s.fiber_sub, h, BasedAddMap.sub,
    (f.bundle (P.bundle X)).fiber_push, f.fiber_sub, c.asRat.fiber_sat]
  rfl

theorem clear (p : S.Cut X) (c : (P.bundle X).Clear (P.chip p)) :
    ∃ b, a.send b = p ∧ a.plus.s.sub b = a.plus.F.sub ((P.bundle X).sat (P.chip p)) := by
  obtain ⟨b,r,h⟩ := a.horizontal p c
  refine ⟨b, a.lens.injective ((T.reindex (hatch x)).injective ?_), r⟩
  have k : (T.const x).mem (a.lens p) := T.d_eq_zero.mp ((a.hue p).symm.trans c)
  rw [a.diagonal, hatch_constant k, D.horizon_app]
  erw [h, a.map.toBasedAddMap.seq_cut (D.fresh x).toBasedAddMap,
    D.see (add I) (x := x) rfl, a.cut]

end Aim

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig
