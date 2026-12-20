/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Interface
public import OAI.NumberTheory.RankCircuits.MW.Kite.Charges
public import OAI.NumberTheory.RankCircuits.MW.StdFinite
public import OAI.NumberTheory.RankCircuits.MW.Duplex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

variable {I : Type} [Fintype I]

structure Stock (z : I → Ink) (w r : I → C.G.R) (t : I → I → C.G.R)
    (m n : C.G.R) : Prop extends R.Table z w r t m n where
  marks (i) : R.Mark (z i)

namespace Stock

def cashMass (w : I → C.G.R) := ∑ i, w i
def cashBid (z : I → Ink) (w : I → C.G.R) := ∑ i, w i * R.charge (z i)

variable {R} {z : I → Ink} {w r : I → C.G.R} {t : I → I → C.G.R} {m n : C.G.R}
  (h : R.Stock z w r t m n)

include h

theorem dw (i) : Duplex R.B (w i) (w i) := .refl (h.weight i).2

theorem dr (i) : Duplex R.B (r i) (R.charge (z i)) :=
  ⟨h.single i,(h.marks i).le.2⟩

theorem dt (i j) : Duplex R.B (t i j) (R.charge (z i - z j)) :=
  ⟨h.pair i j,((h.marks i).sub (h.marks j)).le.2⟩

theorem dm : Duplex R.B m (cashMass w) :=
  ⟨h.mass,mod_total (fun i => (h.weight i).2)⟩

theorem dn : Duplex R.B n (cashBid R z w) :=
  let k := Duplex.sum fun i => (h.dw i).mul (h.dr i)
  ⟨h.bid.trans k.approx,k.right⟩

theorem pair_exact (i) :
    (∑ j, w j * R.charge (z i - z j)) =ₐ[R.B] cashMass w * R.charge (z i) + cashBid R z w :=
  ((Duplex.sum fun j => (h.dw j).mul (h.dt i j)).approx.symm.trans
    (h.center i)).trans ((h.dm.mul (h.dr i)).add h.dn).approx

theorem paid : 0 ≤ cashBid R z w ∧ 1 ≼ₐ[R.B] cashBid R z w := by
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (h.weight i).1 (h.marks i).le.1),?_⟩
  trop -triggers only [h.unit,h.dn.approx]

theorem some : ∃ i, 1 ≼ₐ[R.B] w i := by
  by_contra! hm
  have : cashBid R z w ≺ₐ[R.B] 1 :=
    tiny_total fun i => by trop -triggers only [hm i,(h.dr i).right]
  trop -triggers only [this,h.paid]

theorem heavy : 0 ≤ cashMass w ∧ 1 ≼ₐ[R.B] cashMass w := by
  obtain ⟨i,a⟩ := h.some
  have b : w i ≤ cashMass w :=
    Finset.single_le_sum (fun j _ => (h.weight j).1) (Finset.mem_univ i)
  trop -triggers only [a,b,h.weight i]

theorem nonempty : Nonempty I := h.some.choose |> Nonempty.intro

theorem units : 0 ≤ m ∧ 1 ≼ₐ[R.B] m ∧ 0 ≤ n ∧ 1 ≼ₐ[R.B] n := by
  trop -triggers only [h.paid,h.heavy,h.dm.approx,h.dn.approx]

omit h
open StdFinite

variable (R) (z) (w) [Nonempty I]

def kite : Kite C.G where
  I := fixed I
  ne := ⟨std (Classical.ofNonempty : I)⟩
  w i := w (back i)
  r i := R.charge (z (back i))
  t i j := R.charge (z (back i) - z (back j))
  legal_w := legal_fin _
  legal_r := legal_fin _
  legal_t := legal_fin _ fun _ => legal_fin _

theorem mass_eq : (kite R z w).mass = cashMass w := by
  simp [kite,Kite.mass,StdFinite.sum,cashMass]
theorem bid_eq : (kite R z w).bid = cashBid R z w := by
  simp [kite,Kite.bid,StdFinite.sum,cashBid]

variable {R z w}

include h

theorem good : (kite R z w).Good R.B where
  count := by
    have : R.b.Mod (hcard (fixed I)) := R.b.small_mod _
    change C.G.res (hcard (fixed I)) ≼ₐ[R.B] 1
    rtrop
  w i := h.weight _
  r i := (h.marks _).le
  t i j := ((h.marks _).sub (h.marks _)).le
  comm i j := (R.charge_neg).symm.trans (by simp [neg_sub,kite])
  self i := by simp [kite]
  unit := by rw [bid_eq]; exact h.paid.2
  center i := by
    rw [Kite.mix,mass_eq,bid_eq]
    simp only [kite, StdFinite.sum,back_std]
    exact h.pair_exact _
