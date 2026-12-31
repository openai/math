module

public import OAI.NumberTheory.Langlands.RunBurrow
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.Length.Recover
import OAI.NumberTheory.Langlands.Length.Right
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Balance of burrows

A passive (empty-support) cut p of initial profile r is balanced
against every cut q. Indeed p embeds into a wire of rank r;
move this embedding off q.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Wires.Running

open scoped Ac
open Depths
universe u
variable {N C : Ac.{u}} [Tensor N] [Abel C] [Depths C] [Measured C]
variable [ExtensionKit.{u,u}] {W : Wires N C} [W.Rich]
variable {S : Store} (R : W.Running S) {X Y Z : N} {d : ℝ}

private theorem find_arrow {p : Sb (W.eval d X)} (hp : R.SupportsSb ⊥ p)
    (q : Sb (W.eval d Y)) :
    ∃ Z, W.rank Z = (len C).profile p.obj 0 ∧
      ∃ g : Mor (W.eval d X) (W.eval d Z),
        (len C).sb (g.push p) = (len C).sb p ∧
        ((R.activeAt d).wl Y g).push (R.cyl X q) ≤ R.cyl Z q := by
  have := W.depthBounded
  obtain ⟨Z,hZ⟩ := Rich.has_rank (W := W) _ ((len C).profile_nonneg p.obj 0)
  obtain ⟨a,ha⟩ := Rich.mds_sub X Z (fun _ => d) (fun _ => p)
  have hb : (len C).sb ((W.coeff a d).push p) = (len C).sb p := by
    apply (len C).eq_of_profile_eq ((W.killed_eval _ _).sub _) ((W.killed_eval _ _).sub p)
    intro s _ _
    rw [ha 0 s, hZ, min_eq_left ((len C).profile_le_initial _ _)]
  obtain ⟨t,ht,hq⟩ := (R.storageSb d Y).exists_tiny q
  obtain ⟨m,hm⟩ := S.fresh 1 ht
  have e : R.moveSb m p = p :=
    (hp (m := m) (n := 1)
      (fun _ hu => by rw [bot_unique hu, S.act_bot, S.act_bot])).trans (R.moveSb_one p)
  refine ⟨Z, hZ, (R.storedAt d).move m (W.coeff a d), ?_,
    R.cyl_disjoint hq ((R.storedAt d).supports_move m _) ?_⟩
  · rw [← e, ← moveSb_push, sb_moveSb, sb_moveSb, hb]
  · exact ((le_sdiff.1 hm).2).symm

theorem bound_burrow {p : Sb (W.eval d X)} (hp : R.SupportsSb ⊥ p)
    (t : ℝ) (q : Sb (W.eval d Y)) :
    (len C).sb (R.cyl X q ⊓
      ((W.eval d).map (tBraid X Y).hom).push (R.cyl Y (burrow t p)))
        ≤ (len C).h q.obj t * (len C).profile p.obj 0 := by
  obtain ⟨Z,hZ,g,hg,hq⟩ := R.find_arrow hp q
  let a := (R.activeAt d).wl Y g
  let b (X) := (W.eval d).map (tBraid X Y).hom
  have hb X : (b X).Monic := ((W.eval d).map_isIso (tBraid X Y).hom_isIso).monic
  let r := (b X).push (R.cyl Y p)
  have monoR : (len C).sb (a.push r) = (len C).sb r := by
    have e : b X ≫ₐ a = (R.activeAt d).wr g Y ≫ₐ b Z :=
      ((R.activeAt d).wr_braid g Y).symm
    unfold r
    rw [← Mor.seq_push, e, Mor.seq_push, ← cyl_push,
      (len C).sb_push_monic (hb Z), (len C).sb_push_monic (hb X), sb_cyl, sb_cyl, hg]
  let s := R.cyl X q ⊓ (b X).push (R.cyl Y (burrow t p))
  have h : s ≤ burrow t r := by
    apply inf_le_of_right_le
    rw [cyl_burrow]
    exact push_burrow_le ..
  have hsr : s ≤ r := h.trans inf_le_left
  have l : (len C).sb s ≤ (len C).sb (a.push s) := by
    linarith only [monoR, (len C).sb_mono (inf_le_inf hsr (le_refl a.ker)),
      (len C).sb_push_add a r, (len C).sb_push_add a s]
  apply l.trans
  have hle : a.push s ≤ burrow t (R.cyl Z q) :=
    le_inf ((a.push_mono inf_le_left).trans hq)
      ((a.push_mono h).trans ((push_burrow_le ..).trans inf_le_right))
  have := W.depthBounded
  apply ((len C).sb_mono hle).trans
  rw [← cyl_burrow, sb_cyl, sb_burrow, hZ]

omit [Tensor N] [ExtensionKit.{u,u}] in
private theorem bound_profile {p : Sb (W.eval d X)} {a : Mor (W.eval d X) (W.eval d Y)}
    (ha : ∀ s t, 0 ≤ s → 0 < t →
      (len C).h (lower s p).obj t -
        t * max ((len C).profile p.obj s - W.rank Y) 0 ≤
      (len C).sb (a.push (burrow t (lower s p)))) (s : ℝ) (hs : 0 ≤ s) :
    min ((len C).profile p.obj s) (W.rank Y) ≤ (len C).profile (a.push p).obj s := by
  have := W.depthBounded
  let q := a.push p
  let err := max ((len C).profile p.obj s - W.rank Y) 0
  have hmin : min ((len C).profile p.obj s) (W.rank Y) = (len C).profile p.obj s - err := by
    unfold err
    rcases le_total ((len C).profile p.obj s) (W.rank Y) with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]
  have h : (len C).profile (lower s p).obj 0 - err ≤
      (len C).profile (lower s q).obj 0 := by
    apply le_of_tendsto_of_tendsto
      (((len C).tendsto_sec _ le_rfl).sub_const err)
      ((len C).tendsto_sec _ le_rfl)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have cut : a.push (burrow t (lower s p)) ≤ burrow t (lower s q) := by
      unfold q
      rw [lower_push]
      exact push_burrow_le ..
    have l := (ha _ _ hs ht).trans ((len C).sb_mono cut)
    rw [sb_burrow] at l
    rw [Length.sec, Length.sec, Length.h_zero, Length.h_zero, sub_zero, sub_zero, sub_zero]
    have e : err = t * err / t := (mul_div_cancel_left₀ err ht.ne').symm
    rw [e, ← sub_div]
    exact div_le_div_of_nonneg_right l ht.le
  rw [hmin]
  rwa [profile_lower _ hs le_rfl, profile_lower _ hs le_rfl, add_zero] at h

/-- Criterion designed for compression via balanced burrows. -/
theorem burrow_profile (p : Sb (W.eval d X)) (hz : W.rank Z = 1)
    (a : Mor (W.eval d (X ⊗ₒ Z)) (W.eval d Y))
    (h : ∀ s t, 0 ≤ s → 0 < t →
      (len C).sb (R.cyl Z (burrow t (lower s p)) ⊓ a.ker) ≤
        t * max ((len C).profile p.obj s - W.rank Y) 0)
    (s : ℝ) :
    (len C).profile (a.push (R.cyl Z p)).obj s =
      min ((len C).profile p.obj s) (W.rank Y) := by
  have := W.depthBounded
  have he t : (len C).profile (R.cyl Z p).obj t = (len C).profile p.obj t := by
    rw [profile_cyl, hz, mul_one]
  rw [← he s]
  apply le_antisymm
  · apply le_min _ (((len C).profile_sub _ _).trans (W.profile_eval_le ..))
    have e : a.push (R.cyl Z p) = ((R.cyl Z p).incl ≫ₐ a).range := by
      rw [Mor.range_seq, Sb.range_incl]
    rw [e]
    exact (len C).profile_epic (Mor.factor_epic _) s
  suffices g : ∀ t, 0 ≤ t →
      min ((len C).profile (R.cyl Z p).obj t) (W.rank Y) ≤
        (len C).profile (a.push (R.cyl Z p)).obj t by
    rcases le_total 0 s with hs|hs
    · exact g s hs
    rw [(len C).profile_nonpos_arg _ hs, (len C).profile_nonpos_arg _ hs]
    exact g _ le_rfl
  apply bound_profile
  intro t u ht hu
  rw [he, ← sb_burrow, ← cyl_lower, ← cyl_burrow,
      ← (len C).sb_push_add a (R.cyl Z (burrow u (lower t p)))]
  exact (add_sub_assoc _ _ _).trans_le (add_le_of_nonpos_right (sub_nonpos.mpr (h _ _ ht hu)))

end OAI.NumberTheory.Langlands.Wires.Running
