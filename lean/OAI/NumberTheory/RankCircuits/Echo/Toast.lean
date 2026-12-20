/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Bite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Prism
open NSA HX Growth
set_option synthInstance.maxSize 4096


open HX.Obj
variable {G : Scale} {κH : HX.Sig G} {H : HX G κH} {V : H.Obj}


theorem gap_nonneg (A C E : V.Flag) {u : ℝˢ} (p : 0 ≤ u) (q : u ≤ 1) :
    0 ≤ gap A C E u := by
  rw [gap,A.nd_comm C,A.nd_comm E,A.nd_comm (C.seg E u), sub_nonneg]
  unfold Flag.nd
  rw [Flag.unitPt_seg _ _ (by trop)]
  exact Arena.Pt.d_seg_sq _ _ _ (by xrtrop) (by xrtrop)

namespace Cellar

variable {t : Cellar V}

theorem neutral_bound (t : Cellar V) (P : V.Flag) :
    2*(t.B.npair P - t.A.npair P) ≤ t.stain (t.B+P) := by
  have base : t.B.nd (t.B+P) ≤ P.nnorm := by
    rw [Flag.nd_comm,Flag.nd,Flag.nnorm,Flag.unitPt_add]
    simpa [Arena.Pt.d_zero] using Arena.Pt.d_add t.B.unitPt t.B.unitPt P.unitPt 0
  have i : t.B.npair P + P.nnorm^2 ≤ (t.B+P).npair P := by
    rw [←P.npair_self]
    unfold Flag.npair; rw [Flag.unitPt_add]
    exact Arena.Pt.pair_superadd ..
  have j := (abs_le.mp ((t.B+P).abs_npair_sub t.A P)).2
  rw [Flag.nd_comm] at j
  unfold stain
  nlinarith only [base,i,j,t.B.nd_nonneg (t.B+P),sq_nonneg (t.A.nd (t.B+P)-P.nnorm)]

theorem quadrilateral (t : Cellar V) (X Y : V.Flag) :
    t.stain X ≤ t.stain Y + 2*t.A.nd t.B * Y.nd X := by
  unfold stain
  rw [t.A.nd_sq_npair,t.B.nd_sq_npair,t.A.nd_sq_npair,t.B.nd_sq_npair]
  linarith only [(abs_le.mp (t.A.abs_npair_diff t.B Y X)).2]


namespace Coupe

variable {C E P : V.Flag} {d e : G.R} {u : ℝˢ}
variable (s : t.Sound) (g : t.Coupe C E P d e u)
include g

theorem seg :
    t.stain (C.seg E u) ⪯ₒ[t.ε*t.h] (1-G.res u)*t.stain C + G.res u*t.stain E := by
  have j := g.gap
  have i := gap_nonneg t.A C E g.nn g.le
  unfold Prism.gap at i j; unfold stain
  xtrop only [i,j]

include s

theorem bary_stain (l : t.Radius d) (r : t.Radius e) :
    -(4*t.ρ*t.η * min d e) ⪯ₒ[t.ε*t.h] t.stain (C.seg E u) := by
  have m : t.η * min d e ≼ t.ε := by xtrop only [s.scales,l,r]
  have i := g.bary.mul (t.A.nd_nonneg t.B)
    (show t.A.nd t.B * t.ε ≼ t.ε*t.h by xtrop only [s.movement])
  have j := s.close.mul (show 0 ≤ t.η * min d e by xtrop only [l,r,s.scales])
    (show t.η * min d e * t.h ≼ t.ε*t.h by xtrop only [m])
  xtrop only [i,j,t.neutral_bound P,g.neutral,t.quadrilateral (t.B+P) (C.seg E u)]


theorem prices (l : t.Radius d) (r : t.Radius e) :
    -(8*t.η*t.ρ) ⪯ₒ[t.h] d⁻¹*t.stain C + e⁻¹*t.stain E := by
  have i := (g.bary_stain s l r).trans g.seg
  have j := i.mul (show 0 ≤ d⁻¹ + e⁻¹ by xtrop only [l,r])
    (show (d⁻¹ + e⁻¹)*(t.ε*t.h) ≼ t.h by xtrop only [l,r])
  have a : (d⁻¹+e⁻¹)*G.res u = e⁻¹ := by
    rw [g.ratio]
    have dp := l.1
    have ep := r.1
    field_simp; exact add_comm ..
  have b : (d⁻¹+e⁻¹)*(1-G.res u) = d⁻¹ := by rw [mul_one_sub,a]; ring
  rw [mul_add (d⁻¹+e⁻¹) ((1-_)*t.stain C),←mul_assoc _ _ (t.stain C),b,
    ←mul_assoc _ _ (t.stain E),a] at j
  refine Lax.trans (Lax.of_le ?_) j
  have bound : (d⁻¹+e⁻¹)*min d e ≤ 2 := by xtrop only [l,r]
  xtrop only [bound,s.scales,4*t.ρ*t.η]

end Coupe


theorem Win.scale {C : V.Flag} {d x : G.R} (l : t.Win C d x) :
    t.c * (d⁻¹ * t.stain C) ⪯ₒ[t.ν*t.h] t.ν * (d⁻¹ * x) + 4*t.r := by
  have i := l.paid.mul (show 0 ≤ d⁻¹ by xtrop only [l.radius])
    (show d⁻¹ * (t.ν*t.ε*t.h) ≼ t.ν*t.h by xtrop only [l.radius])
  xtrop only [i,l.radius]

theorem Coupe.combine {C E P : V.Flag} {d e x y : G.R} {u}
    (s : t.Sound) (l : t.Win C d x) (r : t.Win E e y)
    (g : t.Coupe C E P d e u) :
    0 ⪯ₒ[t.ν*t.h] t.ν * (d⁻¹*x + e⁻¹*y + 16*t.η*t.ρ) + 8*t.r := by
  have i := (g.prices s l.radius r.radius).mul (show 0 ≤ t.c by xtrop only [s.scales])
    (show t.c*t.h ≼ t.ν*t.h by xtrop only [s.scales])
  have bonus : t.c*(8*t.η*t.ρ) ≤ t.ν*(16*t.η*t.ρ) := by xtrop only [s.scales]
  xtrop only [i,bonus,l.scale,r.scale]


theorem Coupe.toast {C E P : V.Flag} {d e x y p : G.R} {u}
    (s : t.Sound) (rebate : 0 ⪯ₒ[t.ν*t.h] t.r)
    (pn : 0 ≤ p) (pl : p ≤ 1/4)
    (l : t.Win C d x) (r : t.Win E e y)
    (g : t.Coupe C E P d e u) :
    0 ⪯ₒ[t.ν*t.h]
      t.ν * (p / (4*d)*x + 2*p*t.η*t.ρ) +
      t.ν * (p / (4*e)*y + 2*p*t.η*t.ρ) + t.r := by
  have i := (g.combine s l r).mul_bounded pn (by xtrop only [pn,pl])
  have j := rebate.mul_bounded (show 0 ≤ 1-2*p by xtrop only [pl]) (by xtrop only [pn,pl])
  simp only [div_eq_mul_inv,mul_inv_rev]
  xtrop only [i,j]

end Cellar

end OAI.NumberTheory.RankCircuits.Square.Prism
