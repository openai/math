module

public import OAI.NumberTheory.Langlands.WinSb
public import OAI.NumberTheory.Langlands.Win.WinLaw
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Ring

/-!
Strict subwindows and quotients.

Given a monic map Y → X into a window with exact cuts, its range is
strict of rate r iff Y satisfies the exact window law with rate r.
If X also has a rate, then so does the quotient.

Consequently we can work with subquotients, intervals [S,T] between
two strict subwindows. Pull S along the
inclusion of T; or push T along the quotient by S. The result is
again strict. See `Strict.pull_monic`, `Strict.push_epic`.
-/

public section

namespace OAI.NumberTheory.Langlands.Win

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {X Y Z : Win C} {r s t a b : ℝ}

namespace Strict

variable {S : ∀ a b, Sb (X a b)}

theorem len_all (hs : Strict X S s) (hx : Exact X) (a b) :
    (Langlands.len C).sb (S a b) = max (b - a) 0 * s := by
  rcases le_total a b with h|h
  · rw [hs.len h, max_eq_left (sub_nonneg.mpr h)]
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
    exact le_antisymm ((Length.sb_le ..).trans (Length.isZero _ (hx.isZero h)).le)
      (Length.sb_nonneg ..)

/-- A strict range implies a law on any subwindow presenting it. -/
theorem law_source (hs : Strict X S s) (hx : Exact X)
    {i : Mor Y X} (hi : i.Monic) (hS : ∀ a b, (i.seg a b).range = S a b) :
    Law Y s := by
  rw [monic_iff] at hi
  apply Law.of_monic_epic
  · intro a b
    rw [← hs.len_all hx, ← hS, ← Length.rk_monic _ (hi a b)]
    rfl
  · intro a b c _ k
    apply Mor.Monic.of_seq (g := i.seg a c)
    rw [i.seg_nat le_rfl k]
    exact (hi a b).seq (hx.monic _ k)
  · intro a b c h k y
    have hr : (i.seg b c).range = (Y.ch a c b c ≫ₐ i.seg b c).range := by
      rw [i.seg_nat h le_rfl, Mor.range_seq, hS, hS, hs.push h k]
    have : i.seg b c y ∈ (i.seg b c).range := ⟨_, rfl⟩
    rw [hr] at this
    obtain ⟨z,hz⟩ := this
    exact ⟨z, hi _ _ (by rw [← Mor.seq_apply, hz])⟩

/-- Quotient of a window by a strict subwindow. -/
theorem law_target (hs : Strict X S s) (hx : Law X r)
    {p : Mor X Z} (hp : p.Epic) (hS : ∀ a b, (p.seg a b).ker = S a b) :
    Law Z (r - s) := by
  rw [epic_iff] at hp
  apply Law.of_monic_epic
  · intro a b
    rw [mul_sub, ← hx.len_all, ← hs.len_all hx.toExact, ← hS,
      ← Length.ker_add_rk _ (p.seg a b), Length.rk_epic _ (hp a b), add_sub_cancel_left]
  · intro a b c h k
    rw [Mor.monic_iff]
    intro z hz
    obtain ⟨x,rfl⟩ := hp a b z
    rw [← Mor.seq_apply, ← Mor.mem_ker, ← p.seg_nat le_rfl k, Mor.ker_seq, hS,
      hs.pull h k, ← hS, Mor.mem_ker] at hz
    exact hz
  · intro a b c h _
    apply Mor.Epic.of_seq (f := p.seg a c)
    rw [← p.seg_nat h le_rfl]
    exact (hx.epic h _).seq (hp _ _)

theorem law_obj {U : Sb X} (hs : Strict X U.seg s) (hx : Exact X) :
    Law U.obj s :=
  hs.law_source hx U.incl_monic U.range_seg_incl

theorem law_quot {U : Sb X} (hs : Strict X U.seg s) (hx : Law X r) :
    Law U.quot (r - s) :=
  hs.law_target hx U.proj_epic U.ker_seg_proj

end Strict

/-- A pointwise monic subwindow satisfying the law gives a strict range. -/
theorem Law.strict_of_range (hy : Law Y s) (hx : Exact X)
    {i : Mor Y X} (hi : i.Monic) {S : ∀ a b, Sb (X a b)}
    (hS : ∀ a b, (i.seg a b).range = S a b) : Strict X S s := by
  obtain rfl : (fun a b => (i.seg a b).range) = S := funext fun a => funext (hS a)
  rw [monic_iff] at hi
  refine ⟨isSub_range _, ?_, ?_, ?_⟩
  · intro a b c h k
    refine le_antisymm ?_ ((isSub_range i).sends le_rfl k)
    rintro x ⟨y,hy'⟩
    have hz : Y.ch a c b c y = 0 := hi b c (by
      rw [Mor.map_zero, ← Mor.seq_apply, i.seg_nat h le_rfl, Mor.seq_apply,
        hy', ← Mor.seq_apply, (hx.cut h k).exact.seq_eq_zero, Mor.zero_apply])
    obtain ⟨w,rfl⟩ := ((hy.cut h k).exact y).mp hz
    rw [← Mor.seq_apply, i.seg_nat le_rfl k, Mor.seq_apply] at hy'
    exact ⟨w, (hx.cut h k).monic hy'⟩
  · intro a b c h k
    rw [← Mor.range_seq, ← i.seg_nat h le_rfl, (hy.cut h k).epic.range_seq]
  · intro a b h
    rw [← hy.len h]
    exact Length.rk_monic _ (hi a b)

theorem strict_iff_law_obj (U : Sb X) (hx : Exact X) :
    Strict X U.seg s ↔ Law U.obj s :=
  ⟨fun h => h.law_obj hx, fun h => h.strict_of_range hx U.incl_monic U.range_seg_incl⟩

theorem Law.strict_of_ker (hz : Law Z t) (hx : Law X r)
    {p : Mor X Z} (hp : p.Epic) {S : ∀ a b, Sb (X a b)}
    (hS : ∀ a b, (p.seg a b).ker = S a b) : Strict X S (r - t) := by
  obtain rfl : (fun a b => (p.seg a b).ker) = S := funext fun a => funext (hS a)
  rw [epic_iff] at hp
  refine ⟨isSub_ker _, ?_, ?_, ?_⟩
  · intro a b c h k
    rw [← Mor.ker_seq, p.seg_nat le_rfl k, (hz.cut h k).monic.ker_seq]
  · intro a b c h k
    refine le_antisymm (isSub_ker p h le_rfl) ?_
    intro y hy
    obtain ⟨x,rfl⟩ := hx.epic h c y
    rw [Mor.mem_ker, ← Mor.seq_apply, p.seg_nat h le_rfl, Mor.seq_apply] at hy
    obtain ⟨z,hz⟩ := ((hz.cut h k).exact _).mp hy
    obtain ⟨w,rfl⟩ := hp a b z
    refine ⟨x - X.ch a b a c w, ?_, ?_⟩
    · rw [Mor.mem_ker, Mor.map_sub, ← Mor.seq_apply, p.seg_nat le_rfl k, Mor.seq_apply,
        hz, sub_self]
    · rw [Mor.map_sub, ← Mor.seq_apply, (hx.cut h k).exact.seq_eq_zero,
        Mor.zero_apply, sub_zero]
  · intro a b h
    rw [mul_sub, ← hx.len h, ← hz.len h, ← Length.ker_add_rk _ (p.seg a b),
      Length.rk_epic _ (hp a b), add_sub_cancel_right]

namespace Strict

theorem pull_monic {U : Sb X} (hu : Strict X U.seg s) (hx : Exact X) (hy : Exact Y)
    {i : Mor Y X} (hi : i.Monic) (h : U ≤ i.range) :
    Strict Y (i.pull U).seg s := by
  rw [strict_iff_law_obj _ hy]
  apply hu.law_source hx ((i.pull U).incl_monic.seq hi)
  intro a b
  rw [← Sb.seg_range, Mor.range_seq, Sb.range_incl, Mor.push_pull, inf_eq_left.mpr h]

theorem push_epic {U : Sb X} (hu : Strict X U.seg s) (hx : Law X r) (hz : Law Z t)
    {p : Mor X Z} (hp : p.Epic) (h : p.ker ≤ U) :
    Strict Z (p.push U).seg (t - (r - s)) := by
  have hh : Law (p.push U).quot (r - s) := by
    apply hu.law_target hx (hp.seq (p.push U).proj_epic)
    · intro a b
      rw [← Sb.seg_ker, Mor.ker_seq, Sb.ker_proj, Mor.pull_push, sup_eq_left.mpr h]
  exact hh.strict_of_ker hz (Sb.proj_epic _) (Sb.ker_seg_proj _)

variable {S : ∀ a b, Sb (X a b)}

theorem law_isSub_obj (hs : Strict X S s) (hx : Exact X) : Law hs.isSub.obj s :=
  hs.law_source hx hs.isSub.short.monic (fun _ _ => Sb.range_incl _)

theorem law_isSub_quot (hs : Strict X S s) (hx : Law X r) :
    Law hs.isSub.quot (r - s) :=
  hs.law_target hx hs.isSub.short.epic (fun _ _ => Sb.ker_proj _)

theorem sb (hs : Strict X S s) : Strict X hs.isSub.sb.seg s := by
  rw [show hs.isSub.sb.seg = S from funext fun _ => funext fun _ => IsSub.seg_sb ..]
  exact hs

theorem push_monic (hs : Strict X S s) (hx : Exact X) (hy : Exact Y)
    {i : Mor X Y} (hi : i.Monic) : Strict Y (fun a b => (i.seg a b).push (S a b)) s := by
  apply (hs.law_isSub_obj hx).strict_of_range hy (hs.isSub.short.monic.seq hi)
  intro a b
  rw [Mor.seg_seq, IsSub.seg_incl, Mor.range_seq, Sb.range_incl]

theorem map {D : Ac} [Abel D] [Measured D]
    (hs : Strict X S s) (hx : Exact X) {F : AF C D} (hF : F.Scales r) :
    Strict (map F X) (fun a b => F.sub (S a b)) (r * s) := by
  apply ((hs.law_isSub_obj hx).map hF).strict_of_range (hx.map hF.exact)
    ((exact_map hF.exact).map_monic hs.isSub.short.monic)
  intro a b
  rfl

theorem shift (hs : Strict X S s) (t : ℝ) :
    Strict (shift C t X) (fun a b => S (a+t) (b+t)) s where
  isSub _ _ _ _ h k := hs.isSub (by simpa) (by simpa)
  pull h k := hs.pull (by simpa) (by simpa)
  push h k := hs.push (by simpa) (by simpa)
  len h := by rw [hs.len (by simpa)]; ring

end Strict

end OAI.NumberTheory.Langlands.Win
