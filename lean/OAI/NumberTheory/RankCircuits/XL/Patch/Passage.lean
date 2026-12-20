module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Calendar

/-!
Propagating visibility between beds.
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {a : Anchor p}
variable {wheel : Kq p →* End ℤ_[p] H} {tr : GQ → End ℤ_[p] H}

variable {S R U : Finset Primes} {thin : Option Primes}
variable {V : Finset Primes → Submodule ℤ_[p] H}
variable {b : Gauges a S}

variable {U' : Finset Primes} {thin' : Option Primes}
variable {d d' : Bed b} {y : Site a S}

section
variable {x x' : H} {z w : ℤ_[p]}

private theorem sticks (hx : z • x ≠ 0) (hx' : z • x' ≠ 0)
    (h : w • x = z • x) : w • x' ≠ 0 := by
  intro he
  rcases ValuationRing.dvd_total w (z - w) with ⟨c, hc⟩ | ⟨c, hc⟩
  · apply hx'
    rw [← sub_add_cancel z w, hc, add_smul, mul_comm, mul_smul, he, smul_zero, add_zero]
  · apply hx
    rw [← h]
    conv_lhs => rw [hc]
    rw [mul_comm, mul_smul, sub_smul, h, sub_self, smul_zero]

private theorem wears (hz : z ≠ 0) (hx : p.val ^ z.valuation • x ≠ 0) :
    z • x ≠ 0 := by
  rw [PadicInt.unitCoeff_spec hz, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact fun h => hx ((PadicInt.unitCoeff hz).isUnit.smul_eq_zero.mp h)

omit [Module ℤ_[p] H] in
private theorem mono' {m n : ℕ} (h : m ≤ n) (hx : p.val ^ n • x ≠ 0) :
    p.val ^ m • x ≠ 0 :=
  fun e => hx (addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_of_nsmul_eq_zero e).trans (pow_dvd_pow _ h)))

end

/-- A waypoint from one bed to another. -/
structure Via (d d' : Bed b) (y : Site a S) : Prop where
  solid : y.Solid
  fit : d.Fits y
  ne : d'.mark y ≠ 0

/-- A waypoint at a local interface. -/
def Crossing (q : S) (d d' : Bed b) : Prop :=
  ∃ y, Via d d' y ∧ (y.here q).St ∧ (y.here q).Ur

namespace Calendar.Lit
variable [Loom] [Gear]
variable {K : Calendar wheel tr V b R}

private theorem moveVia (lit : K.Lit U thin d) (safe : d.Safe R U thin)
    (via : Via d d' y)
    (trans : ∀ m : ℕ, ∃ k : ℕ, ∀ n T v, ∀ x ∈ (K.π n).level U thin,
      Cool (K.π n).ops T x → Eigen tr v x → p.val ^ k • x ≠ 0 → Echo b tr y x →
      ∃ x' ∈ (K.π n).level U' thin', Cool (K.π n).ops T x' ∧
        Eigen tr v x' ∧ p.val ^ m • x' ≠ 0) :
    K.Lit U' thin' d' := by
  have ne : unink (d'.mark y) ≠ 0 := by
    intro h
    apply via.ne
    rw [← (d'.ink via.solid).eq, h, map_zero]
  let m := (unink (d'.mark y)).valuation
  obtain ⟨k, hk⟩ := trans m
  obtain ⟨T, h⟩ := lit.echoes safe via.solid via.fit (max k m)
  refine ⟨T, h.mono ?_⟩
  rintro n ⟨x, hx, cold, high, e⟩ s
  obtain ⟨v, hv⟩ := e.eigen
  obtain ⟨x', hx', cold', hv', high'⟩ := hk _ _ _ _ hx cold hv (mono' (le_max_left ..) high) e
  obtain ⟨f, hf, eq⟩ := e.marked d' s
  refine ⟨f, hf, x', hx', cold', ?_⟩
  rw [hv'.play_eq]
  rw [hv.play_eq] at eq
  exact sticks (wears ne (mono' (le_max_right ..) high)) (wears ne high') eq

private theorem pass (lit : K.Lit U thin d) (safe : d.Safe R U thin)
    {q : S} (cross : Crossing q d d')
    (trans : ∀ n, Pass wheel tr (K.π n).J q.val (K.loss q.val)
      ((K.π n).level U thin) ((K.π n).level U' thin')) :
    K.Lit U' thin' d' := by
  obtain ⟨_, via, st, ur⟩ := cross
  exact lit.moveVia safe via (fun m => ⟨_, fun n _ _ _ hx hc hv hn e =>
    trans n m _ _ _ hx hc hv hn (e.test q st ur)⟩)

theorem widen (lit : K.Lit U thin d) (safe : d.Safe R U thin)
    (step : ∃ y, Via d d' y) : K.Lit U none d' :=
  let ⟨_, v⟩ := step
  lit.moveVia safe v (fun m => ⟨m, fun n _ _ _ hx hc hv hn _ =>
    ⟨_, ((K.π n).facts safe.sub safe.mem).2 hx, hc, hv, hn⟩⟩)

/-- Reversible edge between a low and high station.
The upward direction goes through a thin station. -/
theorem edge (K : Calendar wheel tr V b R)
    {q : S} (hq : q.val ∈ U) {low high midst : Bed b}
    (lowOk : low.Safe R (U.erase q.val) none)
    (highOk : high.Safe R U none)
    (midOk : midst.Safe R U (some q.val))
    (down : Crossing q high low)
    (up : Crossing q low midst)
    (out : ∃ y, Via midst high y) :
    K.Lit U none high ↔ K.Lit (U.erase q.val) none low :=
  ⟨fun h => h.pass highOk down (fun n => (K.π n).lower highOk.sub hq),
   fun h => widen (h.pass (thin' := some q.val) lowOk up
      (fun n => (K.π n).raise highOk.sub hq)) midOk out⟩

end Calendar.Lit
end
end OAI.NumberTheory.RankCircuits.XL.Patch
