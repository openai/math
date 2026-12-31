module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkCapacity
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Projection
import OAI.NumberTheory.Langlands.HeckeLFunctions.Drum.Graph
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTensor

/-!
# Exactness, length and kernel dimension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope FundamentalCurve CategoryTheory.Langlands.Prolongation
variable [Serre.Available.{0}] {C : Ac.{0}} [Tensor C]
  {S : Scope C} {R : Arith} {P : S.Paint R}
  {t : CohomTape C} {p : Nat.Primes} {m : ℝ} {X : C}

namespace Site
variable (V : Site P t)

/-- Horizontal wires match the paint wires in the fresh geometry. -/
def seatIso : TI (V.s.wire.seq V.s.i) ((wb P).seq V.F.cT) :=
  V.s.ci.trans V.F.cTI.symm

theorem seatIso_hom (A) :
    (V.seatIso.app A).hom = (V.s.ciso A).hom ≫ₐ (V.F.ciso A).inv := rfl

theorem len (w A) :
    length V.s.H (V.c.H0 w A) = ENNReal.ofReal (V.U.capacity w A) := by
  rw [← V.rr.capacity, ENNReal.ofReal_toReal (V.rr.finite0 _ _)]

theorem mid_length (A) :
    length V.s.H (V.mid A) = ENNReal.ofReal (R.capacity 0 A) := by
  rw [← V.capacity]
  exact V.len 0 _

end Site

namespace Card
variable (K : Card P t p m)

theorem red_kernel (w) (A : K.U.Bundle) :
    (length K.s.H).sb ((K.c.H0 w).map ((red K.u).app A.obj)).ker =
      ENNReal.ofReal (K.U.capacity (w - m) A.obj) := by
  have e := K.good.leftExact w
  have := K.coherent
  rw [← e.sub_ker, AF.sub, ← Length.rk, Length.rk_monic _ (e.map_monic (Sb.incl_monic _)),
    K.len, red_ker, A.eclipse_top K.clean.nonpos, A.capacity_dark K.clean.nonpos,
    K.clean.depth, sub_eq_add_neg]

theorem red_wire (A) : ((K.c.H0 m).map ((red K.u).app (K.s.i A))).IsIso := by
  let B := K.s.emb.bundle A
  have := K.coherent
  change ((K.c.H0 _).map ((red _).app B.obj)).IsIso
  have n := (K.seat.neutral A).obj
  have := K.clean.torsion B.obj
  refine Drum.isIso (faithful K.s.H) ?_ ?_ (K.rr.finite0 _ _)
  · rw [Mor.monic_iff_ker, ← (faithful _).sb_eq_zero, K.red_kernel,
      sub_self, n.capacity]
    simp
  · erw [K.len, K.len, K.U.capacity_torsion _ (reduce K.u B.obj), K.clean.bundle, n.capacity,
      max_eq_left K.pos.le]

theorem len (w A) :
    length K.s.H (K.j w A) = ENNReal.ofReal (m * R.rk A) := by
  have : IsTorsion (foil K.F.toMap K.u A) := K.clean.torsion _
  have := K.coherent
  change length _ (K.c.H0 _ (foil K.F.toMap _ A)) = _
  rw [K.toSite.len, K.U.capacity_torsion, K.clean.degree]

theorem exact (w) : (K.j w).Exact := by
  have e : (K.j w).LeftExact :=
    K.clean.exact.leftExact.seq (K.good.leftExact w)
  intro A B Z i f s
  obtain ⟨b,a⟩ := e s.exact s.monic
  let L := length K.s.H
  have fin (A) : L (K.j w A) ≠ ∞ := K.rr.finite0 _ _
  refine ⟨a,b,Drum.epic (faithful _) ?_ (fin _)⟩
  rw [← ENNReal.add_right_inj (fin A), ← L.rk_monic a, L.rk_add b, L.rk_monic a]
  have nn (A) := mul_nonneg K.pos.le (R.rk_nonneg A)
  rw [K.len, K.len, K.len, R.rk_exact s, mul_add, ENNReal.ofReal_add (nn _) (nn _)]

theorem law : K.drum.Law (length K.s.H) m :=
  ⟨faithful _, K.exact _, K.len _, K.mid_length⟩

private def rad : AT (K.j 0) (K.j m) :=
  (K.c.rad0 p 0 m).pre (foil K.F.toMap K.u)

private theorem wire_radial (X) : ((K.rad).app (P.bundle X).obj).Monic := by
  let i := (reduce K.u).iso (K.seatIso.app X)
  apply Mor.Monic.of_seq (g := (K.c.H0 m).map i.inv)
  change ((K.c.rad0 p 0 m).app _ ≫ₐ _).Monic
  erw [← AT.natural]
  exact ((K.c.H0 0).iso i).inv_monic.seq
    (K.radial X (K.red_wire _))

/-- The reduced radix stays monic in the setting we need: a bundle embedding
rationally in a wire. Factor that embedding through integral arrows into a bundle where
radix is still monic by naturality and both reduced functors inverting isogenies. -/
private theorem radial_of {L : R.Bundle} {e} (he : L.Rat (P.bundle X) e) (mono : e.Monic) :
    ((K.rad).app L.obj).Monic := by
  obtain ⟨A,i,j,eq,hj,r⟩ := Drum.comparison he
  have hi : i.Monic := by
    rw [← L.monic_map_iff A, eq]
    exact mono.seq ((Bundle.monic_map_iff ..).mpr hj)
  apply Mor.Monic.of_seq (g := (K.j m).map i)
  rw [← AT.natural]
  apply ((K.exact _).map_monic hi).seq
  rw [Bundle.rank_eq_rk, Bundle.rank_eq_rk] at r
  have h := Drum.isIso (faithful _) ((K.exact 0).map_monic hj)
    (by rw [K.len, K.len, r]) (K.rr.finite0 _ _)
  erw [← IsoA.inv_hom_seq h.iso ((K.rad).app A.obj), (K.rad).natural j]
  exact h.iso.inv_monic.seq ((K.wire_radial X).seq ((K.exact _).map_monic hj))

theorem ker {L : R.Bundle} {e} (he : L.Rat (P.bundle X) e) (mono : e.Monic) :
    (length K.s.H).sb (K.drum.num.app L.obj).ker =
      ENNReal.ofReal (R.capacity (-m) L.obj) := by
  have h : ((K.c.rad0 p 0 m).app (reduce K.u (K.F.c L.obj))).Monic :=
    K.radial_of he mono
  rw [← K.capacity]
  change (length K.s.H).sb ((K.c.rad0 p 0 m).app _ ≫ₐ (K.c.H0 m).map _).ker = _
  rw [← AT.natural, h.ker_seq]
  exact (K.red_kernel 0 (K.F.bundle L)).trans (by rw [zero_sub]; rfl)

end Card

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
