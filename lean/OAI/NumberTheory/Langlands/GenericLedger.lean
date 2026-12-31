module

public import OAI.NumberTheory.Langlands.FG.GenericLoc
public import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.DepthFlat
import OAI.NumberTheory.Langlands.Length.WinLength

/-!
# Further identifications for the generic theorem
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open Filter Topology

universe u

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]

/-- The prefix existence axiom of `Tower` is automatic for tail projection
of a flat. The other axioms just say tail projection, coherently. Conversely
`Length.flat_win` gives flatness of windows. -/
theorem FB.prefix_from_flat {e d : ℝ} {X Y : C}
    (hx : (len C).Flat e X)
    {p : Mor X Y} (hp : p.Epic) (hex : ExactA (tau d X) p) :
    ∃ g, p ≫ₐ g = tau (e-d) X ∧ g.Monic := by
  have := Length.balanced_of_tau (len C)
  have h : p.ker = (tau (e-d) X).ker := by
    rw [← ExactA.iff_range.mp hex, tau_range, tau_ker]
    exact hx.D_eq (len_faithful _) d
  obtain ⟨g,hg⟩ := hp.exists_desc _ h.le
  refine ⟨g,hg,Mor.monic_iff_ker.mpr (hp.pull_injective ?_)⟩
  rw [← Mor.ker_seq, hg, ← h, Mor.pull_bot]

variable [GenericSeed.{u}] [LengthComplete C] {A B D : FB C}

/-- Denominators for `FG.loc` are precisely defined by the rank criterion. -/
theorem FG.denom_iff (f : Mor A B) :
    Denom f ↔ (len (FG C)).rk ((gen C).map f) = len C (win 1 A) ∧
      (len (FG C)).rk ((gen C).map f) = len C (win 1 B) := by
  rw [Denom, (len_faithful _).isIso_iff, len_gen, len_gen]

/-- Exactness on consecutive arrows (in addition to the strict-short result). -/
theorem gen_exact_of_windows (f : Mor A B) (g : Mor B D)
    (h : ∀ d, ExactA ((win d).map f) ((win d).map g)) :
    ExactA ((gen C).map f) ((gen C).map g) := by
  have hz : f ≫ₐ g = 0 := FB.ext fun d ↦ by rw [AF.map_seq, AF.map_zero]; exact (h d).seq_eq_zero
  apply (len_faithful _).exact_of_rk_add (by rw [← AF.map_seq, hz, AF.map_zero])
  refine tendsto_nhds_unique ((tendsto_gen_rank f).add (tendsto_gen_rank g))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [← add_div, (len C).rk_add (h d), len_gen, (len C).win_eq B d, max_eq_left hd.le,
    mul_div_cancel_left₀ _ hd.ne']

end OAI.NumberTheory.Langlands
