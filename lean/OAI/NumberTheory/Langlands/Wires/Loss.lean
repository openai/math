module

public import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.Length.Recover
import OAI.NumberTheory.Langlands.DepthFlat
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# The small-loss lemma

See Paper 4 probes:loss. To fit a nearly full condition on a wire
in a window, there is a tradeoff between depth lost and rank lost.
At any positive depth cost, one can preserve a through summand of
corank at most the colength of the condition divided by the depth cost.
-/

public section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac
open Depths

universe u
variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C] (W : Wires N C) [W.Rich]
variable {X Y : N} {A B : C} {t d : ℝ}

/-- An epi preserving initial profile is essential. -/
theorem essential (p : Mor (W.eval d X) A)
    (hr : W.rank X ≤ (len C).profile A 0)
    {g : Mor B (W.eval d X)} (he : (g ≫ₐ p).Epic) :
    g.Epic := by
  have := W.depthBounded
  let q := g.range.proj
  have z : g ≫ₐ q = 0 :=
    Mor.range_le_ker_iff.mp (le_of_eq g.range.ker_proj.symm)
  have epi : (bip.lift p q).Epic := by
    intro x
    obtain ⟨y,hy⟩ := g.range.proj_epic (bip.snd.act x)
    obtain ⟨b,hb⟩ := he (bip.fst.act x - p y)
    refine ⟨g b + y, bip.el_ext ?_ ?_⟩
    · rw [← Mor.seq_apply, bip.lift_fst, Mor.map_add, ← Mor.seq_apply, hb, sub_add_cancel]
    · rw [← Mor.seq_apply, bip.lift_snd, Mor.map_add, ← Mor.seq_apply, z,
        Mor.zero_apply, zero_add]
      exact hy
  have h := (((len C).profile_epic epi 0).trans (W.profile_eval_le ..)).trans hr
  rw [Length.profile_bip] at h
  have hl := ((len C).profile_zero_le_iff _ _).mp (nonpos_of_add_le_right h) d
  rw [(len C).h_killed ((W.killed_eval d X).quot g.range), mul_zero] at hl
  apply (len_faithful C).epic_of_rk
  unfold Length.rk
  rw [← (len C).sb_add_quot g.range, le_antisymm hl ((len C).nonneg _), add_zero]

theorem through_split (hd : 0 < d) (u : W.Mat X Y) (hu : (W.coeff u d).Monic) :
    ∃ v : W.Mat Y X, u ≫ₐ v = aid _ := by
  obtain ⟨p,hp⟩ := W.split_monic (W.killed_eval d Y) hu
  obtain ⟨v,hv⟩ := W.lift p
  have hi := W.isIso_of_coeff (u ≫ₐ v) hd (by rw [coeff_seq, hv, hp]; exact .aid _)
  exact ⟨v ≫ₐ hi.iso.inv, by rw [← Mor.seq_assoc]; exact hi.iso.hom_inv⟩

/-- A free summand of optimal rank in a kernel. -/
theorem free_kernel (hd : 0 < d) (p : Mor (W.eval d X) A) (hp : p.Epic) :
    ∃ Y, W.rank X - W.rank Y = (len C).profile A 0 ∧
      ∃ u : W.Mat Y X, (∃ v, u ≫ₐ v = aid _) ∧ W.coeff u d ≫ₐ p = 0 := by
  have := W.depthBounded
  obtain ⟨Z,hZ⟩ := W.has_rank _ ((len C).profile_nonneg A 0)
  obtain ⟨q,hq⟩ := W.cover_sharp Z ((W.killed_eval d X).epic hp) hZ.ge
  obtain ⟨g,hg⟩ := W.projective (W.killed_eval d Z) hq p
  have sh : ShortExactA g.ker.incl g :=
    ⟨g.ker.incl_monic, ExactA.iff_range.mpr g.ker.range_incl,
      W.essential q hZ.le (by rw [hg]; exact hp)⟩
  have hf := Length.flat_left sh (W.flat_eval d X) (W.flat_eval d Z)
  obtain ⟨Y,hY⟩ := W.has_rank _ ((len C).profile_nonneg g.ker.obj 0)
  obtain ⟨i⟩ := W.iso_eval_of_flat Y hf hY
  obtain ⟨u,hu⟩ := W.lift (i.hom ≫ₐ g.ker.incl)
  refine ⟨Y, ?_, u, W.through_split hd _ (hu.symm ▸ i.hom_monic.seq g.ker.incl_monic), ?_⟩
  · have hl := (len C).add sh
    rw [← (len C).iso i, len_eval, len_eval, len_eval, hZ, ← mul_add] at hl
    exact sub_eq_of_eq_add' (mul_left_cancel₀
      (ne_of_gt (hd.trans_le (le_max_left ..))) hl)
  · rw [hu, ← hg, Mor.seq_assoc, ← Mor.seq_assoc g.ker.incl,
      sh.exact.seq_eq_zero, Mor.zero_seq, Mor.seq_zero]

/-- A free summand after depth t fits inside S. -/
theorem loss (S : Sb (W.eval d X)) (hd : 0 < d) (ht : 0 < t) :
    ∃ Y,
      W.rank X - W.rank Y = (len C).profile S.quot t ∧
      t * (W.rank X - W.rank Y) ≤ len C S.quot ∧
      ∃ u : W.Mat Y X, (∃ v, u ≫ₐ v = aid _) ∧
        (W.coeff u d).push (D t (W.eval d Y)) ≤ S := by
  have := W.depthBounded
  let p := S.proj ≫ₐ (K t S.quot).proj
  obtain ⟨Y,hY,u,v,z⟩ := W.free_kernel hd p (S.proj_epic.seq (K _ _).proj_epic)
  change _ = (len C).profile (DK t S.quot) 0 at hY
  rw [Length.profile_DK _ _ ht.le le_rfl, add_zero] at hY
  refine ⟨Y,hY,?_,u,v,?_⟩
  · have h : max t 0 * (len C).profile S.quot t ≤ (len C).h S.quot t :=
      (len C).mul_le_h (fun _ _ hx => (len C).profile_anti S.quot hx.le)
    rw [max_eq_left ht.le] at h
    rw [hY]
    exact h.trans ((len C).h_le ..)
  · rw [Mor.push_le_iff]
    have h : Killed t (W.coeff u d ≫ₐ S.proj).range.obj := by
      apply (le_K_iff _ _).mp
      rw [← (K _ _).ker_proj, Mor.range_le_ker_iff, Mor.seq_assoc]
      exact z
    have := h.le_ker (W.coeff u d ≫ₐ S.proj).factor
    rwa [Mor.ker_factor, Mor.ker_seq, Sb.ker_proj] at this

end OAI.NumberTheory.Langlands.Wires
