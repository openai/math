module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tether
public import OAI.NumberTheory.Langlands.LatticeModifications.SocketLat
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedFil

/-!
# Zip insensitivity

For two frames whose cable coefficients are tethered at level at least
twice the bound plus two, their Hasse pair data are identified in the only
sense needed: there is an arrow, by the identity, carrying also the zip.
This works even if the standard lattice at the wire is replaced by a
one-step sublattice, provided of course that the replacements themselves
agree.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Hasse _root_.OAI.NumberTheory.Langlands.Witt
open Lat hiding map_sub

namespace Insulation

variable {p : ℕ} [Fact p.Prime] {n D : ℕ} {E : Type}
  {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]

local notation "Λ" => Lat.std p n A

structure Thin (M : Lat p n A) : Prop where
  low : shrinkBy 1 Λ ≤ M
  high : M ≤ Λ

lemma thin_std : Thin Λ := ⟨shrinkBy_one_le _,le_rfl⟩

variable {M : Lat p n A}

lemma Thin.within (h : Thin M) : Within 1 M Λ :=
  ⟨(shrinkBy_one_le _).trans h.high,h.low⟩

lemma Thin.map (h : Thin M) (f : A →+* A) : Thin (M.map f) := by
  constructor
  · simpa only [map_shrink,map_std] using map_mono f h.low
  · simpa only [map_std] using map_mono f h.high

lemma margin {x : Pair p D n A} {T : Gauge n E (Laurent p A)} {e b w}
    (hM : Thin x.M) (hT : x.T = Gauge.im e T) (hw : T.Bounded (w : ℕ)) (hb : w+4 ≤ b) :
    x.Margin b := by
  have h : Within w Λ (Lat.gauge x.T Λ) := by
    rw [hT]
    exact (((Lats.within_ghost_iff T w).mpr hw).apply e).symm
  have h' : Within 1 (Lat.gauge x.T Λ) x.N :=
    (hM.map _).within.symm.map (shrinkHom_gauge _)
  have k := hM.within.trans (h.trans h')
  constructor
  · omega
  · exact ((shrinkBy_le_iff _ _ _).mp k.forward).trans (shrinkBy_anti _ (by omega))
  · rw [show (b:ℤ)-1 = 1 + (b-2) by omega, shrinkBy_add]
    exact shrinkBy_mono _ ((shrinkBy_anti _ (by omega)).trans k.backward)

lemma small_difference {T : Gauge n E (Laurent p A)}
    (h : (Gauge.matrix T - 1).Fil 2) (hM : Thin M) (e : E) (v : Vec p n A)
    (hv : v ∈ M.sub) :
    MatUnit.aut (Gauge.im e T) v - v ∈ (shrinkBy 1 M).sub := by
  apply shrinkBy_mono 1 hM.low
  rw [← shrinkBy_add,mem_shrink]
  have t := (Lat.matrix_fil_iff ((T e).val - 1) 2).mp (h e) v (hM.high hv)
  rw [map_sub,map_one,Matrix.sub_mulVec,Matrix.one_mulVec] at t
  exact t

lemma small_relative {T U : Gauge n E (Laurent p A)} {l w : ℤ}
    (h : Gauge.Tether l w T U) (hl : 2*w+2 ≤ l)
    (hM : Thin M) (e : E) (v : Vec p n A) (hv : v ∈ M.sub) :
    MatUnit.aut (Gauge.im e T) v - MatUnit.aut (Gauge.im e U) v ∈
      (shrinkBy 1 (Lat.gauge (Gauge.im e U) M)).sub := by
  rw [← (shrinkHom_gauge _).shrink]
  apply (mem_transport ..).mpr
  refine ⟨_,small_difference (h.symm.rel.weaken (by omega)) hM e v hv,?_⟩
  rw [map_sub,←LinearEquiv.mul_apply,←map_mul,←map_mul]
  rw [mul_inv_cancel_left]

lemma small_le {T U : Gauge n E (Laurent p A)} {l w : ℤ}
    (h : Gauge.Tether l w T U) (hl : 2*w+2 ≤ l) (hM : Thin M) (e : E) :
    Lat.gauge (Gauge.im e T) M ≤ Lat.gauge (Gauge.im e U) M := by
  intro v hv'
  obtain ⟨v,hv,rfl⟩ := (mem_transport ..).mp hv'
  have a := shrinkBy_one_le (Lat.gauge (Gauge.im e U) M) (small_relative h hl hM e v hv)
  rw [← sub_add_cancel (MatUnit.aut _ v) (MatUnit.aut (Gauge.im e U) v)]
  exact Submodule.add_mem _ a ((mem_transport ..).mpr ⟨_,hv,rfl⟩)

lemma arrow {x y : Pair p D n A} {T U : Gauge n E (Laurent p A)} {e : E} {l w : ℤ}
    (h : Gauge.Tether l w T U) (hl : 2*w+2 ≤ l)
    (hx : x.T = Gauge.im e T) (hy : y.T = Gauge.im e U)
    (hM : Thin x.M) (he : y.M = x.M) : x.Arrow y 1 where
  gauge_M := by rw [he,Lat.gauge,map_one,transport_one]
  gauge_N := by
    rw [Lat.gauge,map_one,transport_one]
    unfold Pair.N Pair.back
    rw [hx,hy,he]
    exact (small_le h hl (hM.map _) e).antisymm (small_le h.symm hl (hM.map _) e)
  congrN v hv' := by
    obtain ⟨v,hv,rfl⟩ := (mem_transport ..).mp hv'
    rw [Pair.backGauge,map_one (MatUnit.map _),mul_one,←LinearEquiv.mul_apply,←map_mul,one_mul,
      ←LinearEquiv.mul_apply,←map_mul, inv_mul_cancel_right]
    unfold Pair.N Pair.back
    rw [hx,hy,he]
    exact small_relative h hl (hM.map _) e v hv

end Insulation
end OAI.NumberTheory.Langlands.LatticeModifications
