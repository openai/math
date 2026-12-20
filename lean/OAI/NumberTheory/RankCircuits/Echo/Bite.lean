/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Cellar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Prism
open NSA HX Growth
set_option synthInstance.maxSize 4096


open HX.Obj
variable {G : Scale} {κH : HX.Sig G} {H : HX G κH} {V : H.Obj}


/-- Shifted energy at radius d. -/
def bill (X L : V.Flag) (d : G.R) := X.nd L ^ 2 + 2*d*(X.ntr-L.ntr) + d^2

theorem tail_change (unit : V.volumeUnit = V.dim) (X L : V.Flag) (d : G.R) :
    X.ntail L d ^ 2 - X.ntail L (-d) ^ 2 =
      bill X L d - (X.ntail L (-d) ^ 2 + L.ntail X (-d) ^ 2) := by
  have e := X.unitPt.tail_sum L.unitPt d
  rw [Arena.Pt.d_shift_sq, Obj.mass_unitView, ←unit, div_self V.volumeUnit_pos.ne', mul_one] at e
  change X.ntail L d^2 + L.ntail X (-d)^2 = bill X L d at e
  rw [←e]; ring

namespace Cellar

variable {t : Cellar V} (g : t.Sound)
include g

theorem Sound.movement : t.A.nd t.B ≼ t.h := by
  xtrop only [g.scales,g.close,t.A.nd_nonneg t.B]

theorem Sound.delta : t.Δ ≼ t.h := by
  xtrop only [g.trace,g.movement,(t.A.abs_ntr_sub_le_nd₁ t.B).trans (t.A.nd₁_le_nd t.B)]

namespace Run

variable {κD : HX.Sig G} {D : HX G κD} {U : D.Obj} {Y Z L : U.Flag} {C : V.Flag} {d : G.R}
    (r : t.Run Y Z L C d)
include r


theorem pair_tails :
    t.A.ntail C (-d) ≼ t.h ∧ C.ntail t.A (-d) ≼ t.h := by
  have i := t.A.abs_ntail_sub C t.B C (-d)
  have j := C.abs_ntail_sub t.A C t.B (-d)
  rw [C.nd_self] at i j
  xtrop only [i,j,g.movement,r.left,r.right]

/-- Integrate the owed bound across the two-sided window. -/
theorem bite :
    t.c * bill t.A C d ⪯ₒ[t.ν*t.ε*t.h] t.ν * bill Z L d + 4*d*t.r := by
  have dp := r.radius.1
  obtain ⟨s,lo,hi,p⟩ := Arena.Pt.exists_tail_change_le_weights
    t.A.unitPt C.unitPt Z.unitPt L.unitPt (show -d ≤ d by xtrop only [dp])
    (show 0 ≤ t.c by xtrop only [g.scales]) (show 0 ≤ t.ν by xtrop only [g.scales])
  change t.c*(t.A.ntail C d ^ 2 - t.A.ntail C (-d) ^ 2) ≤
    t.ν * (Z.ntail L d ^ 2 - Z.ntail L (-d) ^ 2) +
      2*(d - -d)*(t.c*t.A.nowe C s - t.ν*Z.nowe L s) at p
  rw [tail_change g.unit,tail_change r.unit] at p
  xtrop only [p,g.scales,r.radius,r.fee lo hi,r.pair_tails g]


theorem target :
    let a := bill Z L d - gain t.Δ d Y Z L
    a ≼ t.ε ^ 2 ∧ a ⪯ₒ[t.ε*t.h] bill t.A C d - t.stain C := by
  have eq : bill Z L d - gain t.Δ d Y Z L =
      Y.nd L ^ 2 + d^2 + 2*d*(t.Δ + (Y.ntr-L.ntr)) := by
    unfold bill gain; ring
  rw [eq]
  constructor
  · xtrop only [g.delta,g.scales,r.trace,r.radius,r.bounded]
  · unfold bill stain
    xtrop only [r.radius,r.power,g.trace,r.trace,r.trace_C]

theorem win : t.Win C d (gain t.Δ d Y Z L) where
  radius := r.radius
  paid := by
    obtain ⟨a,i⟩ := r.target g
    have diff : (t.ν-t.c)*(bill Z L d - gain t.Δ d Y Z L) ≺ t.ν*t.ε*t.h := by
      xtrop only [a,g.scales]
    have j := i.mul (show 0 ≤ t.c by xtrop only [g.scales])
      (show t.c*(t.ε*t.h) ≼ t.ν*t.ε*t.h by xtrop only [g.scales])
    xtrop only [r.bite g,j,diff]

end Run
end Cellar
end OAI.NumberTheory.RankCircuits.Square.Prism
