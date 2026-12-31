module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Table
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Boundary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite.Idle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.MarketLip

/-!
# Visiting the table
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

open Slide
variable {n : ℕ} {R : ℝ} {p q : Price n}
variable {i : Fin n} {l : ℝ}
variable {φ : Degree L} {see : Rule m E → L} {r : ℝ}

variable {F : Table T n} {G : FlagChain L n}

namespace Venue
variable (a : Venue V X z T k total φ see r) (h : F.Shows see G)
include a h

lemma low (pr : 0 ≤ R) (hp : Box R p)
    {s} (hs : φ.profit s = φ.total - s*rk (⊤ : L)) (m : ∀ i, p i ≤ s) :
    F.visit V X z k R p = total - Kite.sales (F.volume X) p := by
  rw [← mul_left_inj' a.pos.ne',a.visit h pr hp,pressure_low G hs m,a.whole,a.volume h p,sub_mul]

end Venue
namespace Staged

variable (s : Staged V X z T k total) (F : Table T n)
include s

lemma gross (pr : 0 ≤ R) (hp : Box R p) :
    total - Kite.sales (F.volume X) p ≤ F.visit V X z k R p := by
  obtain ⟨_,_,_,_,_,_,_,a⟩ := s
  obtain ⟨_,h⟩ := a.shows F
  rw [← mul_le_mul_iff_left₀ a.pos,a.visit h pr hp, sub_mul, ← a.whole, ← a.volume h p]
  exact pressure_whole ..

lemma high (pr : 0 ≤ R) (hp : Box R p) (hn : ∀ i, 0 ≤ p i) :
    F.visit V X z k R p = 0 := by
  obtain ⟨_,_,_,_,_,_,_,a⟩ := s
  obtain ⟨_,h⟩ := a.shows F
  rw [← mul_left_inj' a.pos.ne',a.visit h pr hp,pressure_high _ a.semistable hn,zero_mul]

lemma stable [SurfaceTheorem] (hx : D.Legal m X)
    (pr : 0 ≤ R) (hp : Box R p) (hq : Box R q) :
    |F.visit V X z k R p - F.visit V X z k R q| ≤ len N E * ‖p - q‖ := by
  obtain ⟨_,_,_,_,d,_,_,a⟩ := s
  obtain ⟨G,h⟩ := a.shows F
  rw [← mul_le_mul_iff_left₀ a.pos]
  conv_lhs => rw [← abs_of_pos a.pos, ← abs_mul]
  rw [sub_mul,
    a.visit h pr hp,a.visit h pr hq]
  refine (Kite.pressure_lip G d ..).trans ?_
  rw [← a.top,a.rank ⟨F.cap,le_rfl⟩,mul_right_comm]
  have := a.pos
  gcongr
  exact (Arc.mass_bounds _ F.cap hx).2

end Staged
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
