module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.Stripe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Rank and degree of stripes, under Stage Laws

Degree is additive across sectors: isolate one by passive idempotent,
apply exchange to reverse supermodularity. On each band obtained from
a passive cut it's given by the sector mean (apply sector law to
different roster). Rank needs only the stripe functor scaling. Applies
also to greedy flags by sectors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Var
open scoped Ac

namespace Sheet

open CategoryTheory.Langlands

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} {X Y : C}

namespace Valid
variable {s : Sheet S X}

private theorem fingers [TensorExact C] (hs : s.Valid) {i : s.ι} {W : Finset s.ι}
    (h : i ∉ W) {U V : Sb X}
    (hu : U ≤ s.sector i) (hv : V ≤ W.sup s.sector) :
    ∃ f : Mor s.E s.E, let p := S.move s.w f
      s.inc.push U ⊓ p.ker = ⊥ ∧
      p.push (s.inc.push U) = s.inc.push U ∧
      s.inc.push V ≤ p.ker := by
  obtain ⟨f,on,off⟩ := hs.isolate i
  refine ⟨f, ?_⟩
  intro p
  have le : s.inc.push U ≤ (s.hem i).range := by
    rw [range_hem, ← hs.push_sector]; exact s.inc.push_mono hu
  refine ⟨?_, ?_, ?_⟩
  · rw [← le_bot_iff]
    rintro x ⟨hx,k⟩
    obtain ⟨y,rfl⟩ := Mor.mem_range.mp (le hx)
    rw [Sb.mem_bot, ← on, Mor.seq_apply]
    exact Mor.mem_ker.mp k
  · have e := Mor.push_pull (s.hem i) (s.inc.push U)
    rw [inf_eq_left.mpr le] at e
    rw [← e, ← Mor.seq_push]
    rw [show s.hem i ≫ₐ p = s.hem i from on]
  · rw [Mor.push_le_iff]
    apply hv.trans
    apply Finset.sup_le
    intro j hj
    rw [← Mor.push_le_iff, hs.push_sector, ← range_hem, Mor.range_le_ker_iff]
    exact off j (by rintro rfl; contradiction)

theorem inf_separate [TensorExact C] (hs : s.Valid) {i : s.ι} {W : Finset s.ι}
    (h : i ∉ W) {U V : Sb X}
    (hu : U ≤ s.sector i) (hv : V ≤ W.sup s.sector) :
    U ⊓ V = ⊥ := by
  obtain ⟨_,e,_,k⟩ := hs.fingers h hu hv
  rw [← le_bot_iff, ← hs.monic.push_le_push, hs.monic.push_inf, Mor.push_bot, ← e]
  exact inf_le_inf_left _ k

section Ranks
variable [TensorExact C] [Measured C]

theorem rk_sup_separate (hs : s.Valid) (W : Finset s.ι) {u : s.ι → Sb X}
    (hu : ∀ i, u i ≤ s.sector i) :
    rk (W.sup u) = ∑ i ∈ W, rk (u i) := by
  classical
  induction W using Finset.induction_on with
  | empty => simp [Sb.rk_bot]
  | @insert i W h ih =>
    have le : W.sup u ≤ W.sup s.sector := Finset.sup_mono_fun fun i _ => hu i
    rw [Finset.sup_insert, Finset.sum_insert h, ← ih, ← rk_sup_add_rk_inf,
      hs.inf_separate h (hu i) le, Sb.rk_bot, add_zero]

theorem sum_sector (hs : s.Valid) : ∑ i, rk (s.sector i) = len C X := by
  rw [← hs.rk_sup_separate _ (fun i => le_rfl), hs.top, Sb.rk_top]

omit [Measured C] in
theorem greedy_inf {n} (hs : s.Valid) (e : Fin n ≃ s.ι) (i) :
    s.sector (e i) ⊓ (hs.greedy e).lo i = ⊥ := by
  dsimp only [FlagChain.lo, greedy]
  exact hs.inf_separate (by simp) le_rfl le_rfl

theorem greedy_rk {n} (hs : s.Valid) (e : Fin n ≃ s.ι) (i) :
    rk ((hs.greedy e).hi i) = rk (s.sector (e i)) + rk ((hs.greedy e).lo i) := by
  rw [hs.greedy_hi, ← rk_sup_add_rk_inf]
  rw [hs.greedy_inf, Sb.rk_bot, add_zero]

end Ranks

variable [Abel N]

theorem band_le [TensorExact C] (hs : s.Valid) (i : s.ι) (U) :
    hs.band i U ≤ s.sector i := by
  rw [← hs.range_exit]
  exact Mor.push_le_range ..

theorem rk_striped [TensorExact C] [Measured C] (hs : s.Valid) (u) :
    rk (hs.striped u) = ∑ i, rk (hs.band i (u i)) :=
  hs.rk_sup_separate _ fun _ => hs.band_le ..

private theorem band_shape [TensorExact C] (hs : s.Valid) (i : s.ι) (U) :
    ∃ r : Roster s.w s.E Unit,
      r.mat () = s.r.mat i ∧ s.inc.push (hs.band i U) = S.sector r () := by
  refine ⟨⟨fun _ => _, fun _ => U.obj, fun _ => U.incl ≫ₐ s.r.enter i⟩, rfl, ?_⟩
  rw [band, ← Mor.seq_push, exit_inc, AF.sub, ← Mor.range_seq]
  change (((s.warp i).obj ◁ₐ S.amp.map U.incl) ≫ₐ
      (s.warp i).incl ⊗ₐ S.amp.map (s.r.enter i)).range = _
  rw [tMap_seq_tMap, Mor.aid_seq, ← AF.map_seq, Mor.range_tensor, Sb.range_incl]
  rfl

end Valid

variable [Abel N] [Measured N] [Measured C]

theorem stripe_scales [TensorMeasured C] (s : Sheet S X) (L : S.Laws) (i : s.ι) :
    (s.stripe i).Scales (rk (s.warp i)) := by
  have h := L.amp.seq (tLeft_scales (s.warp i).obj)
  rw [one_mul] at h
  exact h

namespace Valid
variable {s : Sheet S X}

theorem rk_band [TensorMeasured C] (hs : s.Valid) (L : S.Laws) (i : s.ι) (U) :
    rk (hs.band i U) = rk (s.warp i) * rk U :=
  ((len C).sb_push_monic (hs.exit_monic i) _).trans ((s.stripe_scales L i).sb_mul _)

theorem rk_sector [TensorMeasured C] (hs : s.Valid) (L : S.Laws) (i : s.ι) :
    rk (s.sector i) = rk (s.warp i) * len N (s.r.p i) := by
  rw [← hs.band_top, hs.rk_band L, Sb.rk_top]

variable [TensorExact C]

theorem reg_band (hs : s.Valid) (L : S.Laws) (i : s.ι) (U) : s.reg (hs.band i U) := by
  obtain ⟨r, -, h⟩ := hs.band_shape i U
  rw [reg, h]; exact L.regular_sector ..

theorem g_band (hs : s.Valid) (L : S.Laws) (i : s.ι) (U) :
    s.g (hs.band i U) = rk (hs.band i U) • s.mean i := by
  obtain ⟨r, k, h⟩ := hs.band_shape i U
  rw [g, h, L.g_sector, k, ← h, Sb.rk_eq, (len C).sb_push_monic hs.monic]; rfl

theorem reg_sector (hs : s.Valid) (L : S.Laws) (i : s.ι) : s.reg (s.sector i) := by
  rw [← hs.band_top]
  exact hs.reg_band L ..

theorem g_sector (hs : s.Valid) (L : S.Laws) (i : s.ι) :
    s.g (s.sector i) = rk (s.sector i) • s.mean i := by
  rw [← hs.band_top]; exact hs.g_band L ..

omit [TensorExact C] in
theorem reg_sup_family (L : S.Laws) {ι : Type} (W : Finset ι)
    {u : ι → Sb X} (hu : ∀ i, s.reg (u i)) : s.reg (W.sup u) := by
  classical
  induction W using Finset.induction_on with
  | empty =>
      rw [Finset.sup_empty, reg, Mor.push_bot]
      exact L.regular_bot ..
  | insert _ _ _ ih =>
      rw [Finset.sup_insert, reg, Mor.push_sup]
      exact L.regular_sup (hu _) ih

theorem reg_striped (hs : s.Valid) (L : S.Laws) (u) : s.reg (hs.striped u) :=
  reg_sup_family L _ fun _ => hs.reg_band L ..

theorem reg_top (hs : s.Valid) (L : S.Laws) : s.reg ⊤ := by
  rw [← hs.striped_top]
  exact hs.reg_striped L _

theorem reg_greedy (hs : s.Valid) (L : S.Laws) {n} (e : Fin n ≃ s.ι) (k) :
    s.reg ((hs.greedy e).cut k) :=
  reg_sup_family L _ (hs.reg_sector L)

private theorem detect {ι : Type} [Fintype ι] {X Y : M.Sq ι}
    (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (h : ∀ Z, M.PSD Z → M.eval X Z = M.eval Y Z) : X = Y := 
  M.ext_square hx hy fun x => h _ (M.psd_square x)

/-- Across separate bands degrees add. The move supplied by the split
roster extracts U and kills V; apply exchange with zero target. -/
theorem g_separate (hs : s.Valid) (L : S.Laws) {i : s.ι} {W : Finset s.ι}
    (h : i ∉ W) {U V : Sb X}
    (hu : U ≤ s.sector i) (hv : V ≤ W.sup s.sector)
    (ru : s.reg U) (rv : s.reg V) : s.g (U ⊔ V) = s.g U + s.g V := by
  obtain ⟨f,e,on,k⟩ := hs.fingers h hu hv
  unfold g; rw [Mor.push_sup]
  refine detect (L.herm (L.regular_sup ru rv)) ((L.herm ru).add (L.herm rv)) ?_
  intro Z hz
  have d0 : S.d Z (⊥ : Sb (S.room s.w s.E)) = 0 := by
    rw [Stage.d,L.g_bot,M.zero_eval]; rfl
  have off : (S.move s.w f).push (s.inc.push V) = ⊥ := by
    rw [← le_bot_iff, Mor.push_le_iff, Mor.pull_bot]; exact k
  rw [M.add_eval, LinearMap.add_apply]
  apply le_antisymm
  · have ex := L.exchange f (L.regular_sup rv ru) (L.regular_bot ..) hz
    rw [Mor.push_sup, on, off, bot_sup_eq, sup_bot_eq, Mor.pull_bot,
      sup_inf_assoc_of_le _ k, e, sup_bot_eq, d0, add_zero, sup_comm, add_comm] at ex
    exact ex
  have ex := L.supermod ru rv hz
  rw [← hs.monic.push_inf, hs.inf_separate h hu hv, Mor.push_bot, d0, add_zero] at ex
  exact ex

theorem g_sup_separate (hs : s.Valid) (L : S.Laws) (W : Finset s.ι) {u : s.ι → Sb X}
    (hu : ∀ i, u i ≤ s.sector i) (ru : ∀ i, s.reg (u i)) :
    s.g (W.sup u) = ∑ i ∈ W, s.g (u i) := by
  classical
  induction W using Finset.induction_on with
  | empty => rw [Finset.sup_empty, g, Mor.push_bot, L.g_bot, Finset.sum_empty]
  | insert i W h ih =>
    rw [Finset.sup_insert, Finset.sum_insert h, ← ih]
    exact hs.g_separate L h (hu i) (Finset.sup_mono_fun fun _ _ => hu _)
      (ru _) (reg_sup_family L W ru)

theorem g_striped (hs : s.Valid) (L : S.Laws) (u) :
    s.g (hs.striped u) = ∑ i, rk (hs.band i (u i)) • s.mean i := by
  rw [striped, hs.g_sup_separate L _ (fun _ => hs.band_le ..) (fun _ => hs.reg_band L ..)]
  simp_rw [hs.g_band L]

theorem formula (hs : s.Valid) (L : S.Laws) :
    s.g ⊤ = ∑ i, rk (s.sector i) • s.mean i := by
  simpa only [hs.striped_top, hs.band_top] using hs.g_striped L (fun _ => ⊤)

theorem greedy_g (hs : s.Valid) (L : S.Laws) {n} (e : Fin n ≃ s.ι) (i) :
    s.g ((hs.greedy e).hi i) =
      rk (s.sector (e i)) • s.mean (e i) + s.g ((hs.greedy e).lo i) := by
  rw [hs.greedy_hi, ← hs.g_sector L]
  exact hs.g_separate L (by simp) le_rfl le_rfl (hs.reg_sector L _) (hs.reg_greedy L ..)
