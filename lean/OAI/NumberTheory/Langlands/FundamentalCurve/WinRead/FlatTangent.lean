module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowFlat
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadTangent
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.MatchApprox
import OAI.NumberTheory.Langlands.RankPP.RankLip
import Mathlib.Tactic.Linarith

/-!
# Tangent existence from flat density
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open Filter Topology

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
variable {p : ℝ → WinRead S} {H K : S.Sub} {r : ∀ {X}, S.pred X → S.pred X}

theorem Tangent.flat (h : Tangent p H r) {X} (m : Merge H K X)
    (hm : ∀ᶠ d in 𝓝[>] (0:ℝ), m.Flat (p d).sp) : m.Flat r := by
  let j : PPTerm S.pred m.Y := .sup (.var m.left) (.var m.right)
  exact
    { joint := h.term_eq (.var (m.left ⊔ m.right)) j id (hm.mono fun _ h => h.joint)
      final := h.term_eq (.var m.out) (j.pre m.f) id (hm.mono fun _ h => h.final) }

section

variable (hg : ∀ d, (p d).Good d) (hl : ∀ d, (p d).Lights H)

private theorem dist_sup_left {d : ℝ} {X} (x y z : (p d).pred X) :
    dist (x ⊔ y) (x ⊔ z) ≤ dist y z := by
  have h : dist (x ⊔ y) (x ⊔ z) + dist (x ⊓ y) (x ⊓ z) ≤ dist x x + dist y z :=
    rdist_sup_add_rdist_inf ..
  rw [dist_self, zero_add] at h
  exact (le_add_of_nonneg_right dist_nonneg).trans h

include hl

private theorem merge_matches {X} (m : Merge H K X)
    (hm : ∀ᶠ d in 𝓝[>] (0:ℝ), m.Flat (p d).sp)
    (hk : ∃ y, H.mem y ∧ Matches p m.right y) :
    ∃ y, H.mem y ∧ Matches p m.out y := by
  obtain ⟨y, hy, hmy⟩ := hk
  refine ⟨S.pre m.f (m.left ⊔ y), H.pre _ (H.sup m.left_mem hy),
    matches_iff.mpr fun ε he => ?_⟩
  filter_upwards [hm, matches_iff.mp hmy ε he] with d hd h
  rw [hd.final, (hl d).sp_pre _ (H.sup m.left_mem hy), (hl d).sp_sup m.left_mem hy]
  exact ((p d).dist_pre ..).trans ((dist_sup_left ..).trans h)

include hg

/-- If generators match horizontal cuts, and presentations flat on short
windows are dense after spectators, then all cuts match horizontal cuts.
Requires uniform descent + completeness for the horizontal subsystem. -/
theorem tangent_of_flat [H.sys.Attained]
    (hk : ∀ ⦃X⦄ (x : S.pred X), K.mem x → ∃ y, H.mem y ∧ Matches p x y)
    (hf : FlatDense H K (fun m => ∀ᶠ d in 𝓝[>] (0:ℝ), m.Flat (p d).sp)) :
    ∃ r, Tangent p H r := by
  have hall {X} (x : S.pred X) : ∃ y, H.mem y ∧ Matches p x y := by
    refine Near.match_limit hg hl (fun ε he => ?_)
    have hε : 0 < ε/6 := by linarith only [he]
    obtain ⟨Q, hQ, m, hm, hd⟩ := hf.approx x _ hε
    obtain ⟨u, hu, hmu⟩ := merge_matches hl m hm (hk _ m.right_mem)
    have h := (Near.of_dist hg hd).trans (matches_iff.mp hmu _ (mul_pos hε hQ))
    rw [← add_mul] at h
    obtain ⟨v, hv, hnv⟩ := h.descend hg hl hQ hu
    exact ⟨v, hv, hnv.mono (by linarith only)⟩
  choose r hr hm using @hall
  exact ⟨@r, hg, hl, @hr, @hm⟩

end

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
