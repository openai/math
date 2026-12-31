module

public import OAI.NumberTheory.Langlands.UFrame.BrewWindow
public import OAI.NumberTheory.Langlands.Wires.TauLift
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Brew lift with infinitesimal scalar

For an internal family of relations whose Brew images are graph
relations (not a priori raw arrows), the graphs all lift to actual raw
arrows after precomposition by a single suitable infinitesimal scalar.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac

open Wires Filter
open scoped Topology

variable [Serre.Available.{0}] [Brew]
variable {I : Type} (U : UFrame I) (P : I → Cloud) [∀ i, (P i).Central]
variable (d : ℝ)

local notation "A" => U.brew P
local notation "see" => U.pass P

/-- Cellwise scalar. -/
def twist (X : (A).N) (s : I → ℝ) :
    Mor ((A).W.eval d X) ((A).W.eval d X) :=
  U.bedge P d d X X fun i => tau (s i) _

lemma twist_bedge (X Y : (A).N) (s : I → ℝ) (f : U.RawEdge P d d X Y) :
    U.twist P d X s ≫ₐ U.bedge P d d X Y f =
      U.bedge P d d X Y f ≫ₐ U.twist P d Y s := by
  rw [twist, twist, ← bedge_seq, ← bedge_seq]
  simp only [tau_nat]

omit [∀ i, (P i).Central] in
lemma brew_window_len (X : (A).N) :
    Tendsto (fun i => len (P i).C ((P i).W.eval d (see i X))) U.f
      (𝓝 (len (A).C ((A).W.eval d X))) := by
  simp only [len_eval]
  exact tendsto_const_nhds.mul (U.tendsto_brew_rank P X)

lemma twist_iso (X : (A).N) {s : I → ℝ} (hs : Tendsto s U.f (𝓝 0)) :
    (U.twist P d X s).IsIso := by
  have h : Tendsto (fun i => (len (P i).C).h ((P i).W.eval d (see i X)) (s i)) U.f (𝓝 0) := by
    simp only [h_eval]
    simpa only [max_eq_right (min_le_left (0:ℝ) d), zero_mul] using
      ((hs.min (tendsto_const_nhds (x := d))).max
        (tendsto_const_nhds (x := 0))).mul (U.tendsto_brew_rank P X)
  have h' : (len (A).C).rk (U.twist P d X s) = len (A).C ((A).W.eval d X) := by
    rw [← add_zero ((len (A).C).rk _)]
    refine tendsto_nhds_unique ((U.bedge_rk P d d X X (fun i => tau (s i) _)).add h)
      ((U.brew_window_len P d X).congr ?_)
    intro i
    rw [Length.rk, tau_range, Length.sb_D_add_h]
  exact ((len_faithful _).monic_of_rk h').isIso ((len_faithful _).epic_of_rk h')

section

variable (X Y : (U.brew P).N) (p : U.RawEdge P d d Y X)

lemma tends_miss (r : U.RawCut P d Y) :
    Tendsto (fun i => (P i).W.miss (p i) (r i)) U.f
      (𝓝 ((A).W.miss (U.bedge P d d Y X p) (U.bsub P d Y r))) := by
  rw [miss, ← bsub_push]
  exact (U.brew_window_len P d X).sub (U.bsub_len P d X _)

variable {Z : Type} [Nonempty Z]
variable (r : ∀ i, Z → Sb ((P i).W.eval d (U.pass P i Y)))
variable [U.CI]

lemma pay_miss
    (h : ∀ z : I → Z, (U.bedge P d d Y X p).push (U.bsub P d Y fun i => r i (z i)) = ⊤) :
    ∃ s : I → ℝ, (∀ i, 0 < s i) ∧ Tendsto s U.f (𝓝 0) ∧
      ∀ᶠ i in U.f, ∀ z, (P i).W.miss (p i) (r i z) / s i ≤ s i := by
  obtain ⟨a, -, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have e (n : ℕ) :
      ∀ᶠ i in U.f, ∀ z, (P i).W.miss (p i) (r i z) / a n ≤ a n := by
    refine U.eventually_forall.mpr fun z => ?_
    have := U.tends_miss P d X Y p (fun i => r i (z i))
    rw [miss, h z, Length.sb_top, sub_self] at this
    exact (this.eventually (ge_mem_nhds (mul_pos (pos n) (pos n)))).mono
      fun _ hi => (div_le_iff₀ (pos n)).mpr hi
  obtain ⟨f,l,e'⟩ := U.diagonal e
  exact ⟨_, fun i => pos (f i), lim.comp l, e'.mono fun i hi => hi (f i) le_rfl⟩

lemma land_family
    (h : ∀ z : I → Z, (U.bedge P d d Y X p).push (U.bsub P d Y fun i => r i (z i)) = ⊤) :
    ∃ s : I → ℝ, Tendsto s U.f (𝓝 0) ∧
      ∃ g : ∀ i, Sb ((P i).W.eval d (see i Y)) →
        Mor ((P i).W.eval d (see i X)) ((P i).W.eval d (see i Y)),
      ∀ z : I → Z,
        let u := U.bedge P d d X Y (fun i => g i (r i (z i)))
        u.range ≤ U.bsub P d Y (fun i => r i (z i)) ∧
          u ≫ₐ U.bedge P d d Y X p = U.twist P d X s := by
  obtain ⟨s,pos,lim,e⟩ := U.pay_miss P d X Y p r h
  choose g range rk using fun i => (P i).W.tau_land (pos i) (p i)
  refine ⟨s,lim,g, fun z => ⟨?_,?_⟩⟩
  · rw [← bsub_range]
    exact U.bsub_mono_ae P d Y (.of_forall fun i => range i _)
  · symm
    rw [← sub_eq_zero, twist, ← bedge_seq, ← bedge_sub]
    apply (len_faithful _).rk_eq_zero.mp
    refine le_antisymm ?_ (Length.rk_nonneg ..)
    have l : Tendsto (fun i => max d 0 * s i) U.f (𝓝 0) := by
      simpa only [mul_zero] using lim.const_mul (max d 0)
    exact le_of_tendsto_of_tendsto (U.bedge_rk P d d X X _) l (e.mono fun i hi =>
      (rk i _).trans (mul_le_mul_of_nonneg_left (hi _) (le_max_right ..)))

end

/-- If every choice from an internal family of relations is a graph,
there is a single infinitesimal twist making all these graphs liftable
by a rule on raw relations. -/
lemma twist_family [U.CI] (X Y : (A).N) {Z : Type} [Nonempty Z]
    (r : ∀ i, Z → Sb ((P i).W.eval d (see i (bip X Y))))
    (f : (I → Z) → Mor ((A).W.eval d X) ((A).W.eval d Y))
    (h : ∀ z, U.bsub P d (bip X Y) (fun i => r i (z i)) = ((A).W.eval d).graphSb (f z)) :
    ∃ s : I → ℝ, Tendsto s U.f (𝓝 0) ∧
      ∃ g : ∀ i, Sb ((P i).W.eval d (see i (bip X Y))) →
        Mor ((P i).W.eval d (see i X)) ((P i).W.eval d (see i Y)),
      ∀ z, U.bedge P d d X Y (fun i => g i (r i (z i))) = U.twist P d X s ≫ₐ f z := by
  obtain ⟨s,hs,g,hg⟩ := U.land_family P d X (bip X Y)
    (fun i => ((P i).W.eval d).map ((see i).map bip.fst)) r fun z => by
      rw [bedge_map, h]
      exact top_unique fun x _ => ⟨((A).W.eval d).pair x (f z x), by simp, AF.fst_pair ..⟩
  refine ⟨s,hs,fun i p => g i p ≫ₐ ((P i).W.eval d).map ((see i).map bip.snd), fun z => ?_⟩
  obtain ⟨le,eq⟩ := hg z
  rw [bedge_seq, bedge_map]
  rw [bedge_map] at eq
  rw [h] at le
  rw [← eq]
  refine Mor.ext fun x => ?_
  rw [Mor.seq_apply, Mor.seq_apply, Mor.seq_apply]
  exact (le ⟨x,rfl⟩ : _ = _).symm

end OAI.NumberTheory.Langlands.UFrame
