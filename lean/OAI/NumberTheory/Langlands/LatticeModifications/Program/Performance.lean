module

import OAI.NumberTheory.Langlands.LatticeModifications.Convex

public import OAI.NumberTheory.Langlands.LatticeModifications.Capture
public import OAI.NumberTheory.Langlands.LatticeModifications.Program

/-!
# Scalar performances

Transfer combinators for the numeric laws.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Program
open Filter PressureStat
open scoped Ac _root_.Topology

variable [GenericKit.{0}] [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p} {j : Program f U l y}

abbrev Voice (f : Fleet R p) (I : Type) := I → f.Single

def Valid (j : Program f U l y) := ∀ e, (j.cap e).Valid U

abbrev sheet (hv : j.Valid) (e) :=
  ((j.cap e).book (hv e) j.v).book

abbrev sky (j : Program f U l y) := U.Sky j.poses
abbrev home (j : Program f U l y) := ⋃ n, U.sees (j.tier n)

abbrev env (hv : j.Valid) (h : j.sky → ℝ) (e) :=
  (sheet hv e).surface.env j.home h
abbrev value (hv : j.Valid) (h : j.sky → ℝ) (e) :=
  rk (env hv h e)

structure Plays (hv : j.Valid) (b : j.price) (h : j.sky → ℝ) : Prop where
  shadows : Shadows U j.tier b h
  forms e : (sheet hv e).surface.Forms (env hv h e) j.home h
  hears : ∃ Γ : Set (Set j.Pose), Γ.Countable ∧ ∀ e, Hears (sheet hv e) Γ j.home h
  bound : ∃ M, ∀ e, value hv h e ≤ M

namespace Plays

variable {hv : j.Valid} {b c : j.price} {g h : j.sky → ℝ} (hh : Plays hv b h)
include hh

lemma max (hg : Plays hv c g) :
    Plays hv (fun x => max (b x) (c x)) (fun x => max (h x) (g x)) where
  shadows := hh.shadows.max hg.shadows
  forms e := Surface.forms_env ⟨_,(hh.forms e).max (hg.forms e)⟩
  hears := by
    obtain ⟨Γ,ct,hs⟩ := hh.hears
    obtain ⟨Δ,ct',hs'⟩ := hg.hears
    exact ⟨_,ct.union ct',fun e => (hs e).max (hs' e)⟩
  bound := by
    obtain ⟨M,hM⟩ := hh.bound
    obtain ⟨N,hN⟩ := hg.bound
    refine ⟨M + N, fun e => ?_⟩
    unfold value env
    rw [((hh.forms e).max (hg.forms e)).env]
    refine le_trans ?_ (add_le_add (hM e) (hN e))
    unfold value
    rw [← rk_sup_add_rk_inf]
    exact le_add_of_nonneg_right (Snapshot.rk_bot.ge.trans (rk_mono bot_le))

lemma seen (a : j.arrays) (e : Voice f I) :
    PressureStat.seen U (j.arrayCost b) a e = rk ((sheet hv e).take (rollTab b a.val)) :=
  (Capsule.tendsto_roll (hv e) j.v hh.shadows.top a.prop).limUnder_eq

variable [U.CI] [Nonempty f.Single]

lemma reports : Reports U (j.arrayCost b) (value hv h) := by
  obtain ⟨Γ,ct,hs⟩ := hh.hears
  exact reports_of_capture (Y := fun _ => f.Single) (L := j.length b)
    j.arrays_nonempty j.arrays_directed ct hh.bound fun e =>
      Capsule.capture hh.shadows j.tier_mono (hs e) (hh.forms e)

variable (m : I → Statistic f.Single)

lemma regular : j.Regular m b := hh.reports.regular _

lemma transfer (hg : Plays hv c g) {d}
    (h : ∀ e, value hv h e - value hv g e ≤ d) :
    j.pressure m b - j.pressure m c ≤ d :=
  hh.reports.transfer m hg.reports h

lemma energy (hg : Plays hv c g) {d}
    (h : ∀ e, value hv h e - value hv g e ≤ d) :
    j.Energy m b c d :=
  ⟨hh.regular m,hg.regular m,hh.transfer m hg h⟩

end Plays

variable {hv : j.Valid}
  {b c : j.price} {g h : j.sky → ℝ}

private lemma offer_path {b : ℝ → j.price} {h : ℝ → j.sky → ℝ}
    (hh : ∀ t, Plays hv (b t) (h t))
    (shift : ∀ t d x, b (t-d) x = b t x - d)
    (a : j.arrays) (e : Voice f I) :
    IsOfferPath (fun t => (sheet hv e).take (rollTab (b t) a.val)) where
  isLower := fun _ _ _ _ => trivial
  lower_eq t _ d hd := by
    have hf := fun u => Capsule.files_roll (hv e) j.v (hh u).shadows.top a.prop
    rw [← (hf t).take_sub hd]
    apply le_antisymm
    · refine ((hf t).sub hd).take_mono (hf _) (.of_forall fun x _ => ?_)
      by_cases hx : x.2 ∈ a.val x.1
      · simp [rollTab,hx,shift]
      · simp [rollTab,hx,hd]
    · refine (hf _).take_mono ((hf t).sub hd) (.of_forall fun x => ?_)
      by_cases hx : x.2 ∈ a.val x.1 <;> simp [rollTab,hx,shift]

variable [U.CI] [Nonempty f.Single] {m : I → Statistic f.Single}

lemma convex_shift {b : ℝ → j.price} {h : ℝ → j.sky → ℝ}
    (hh : ∀ t, Plays hv (b t) (h t))
    (shift : ∀ t d x, b (t-d) x = b t x - d)
    (hm : ∀ i, (m i).Fair) :
    ConvexOn ℝ Set.univ (fun t => j.pressure m (b t)) := by
  refine convex_pressure (fun t => (hh t).reports) hm (fun a e => ?_)
  refine ((offer_path hh shift a e).convexOn_gap ⊥).congr ?_
  intro t _
  dsimp only
  rw [(hh t).seen a e, gap_eq, sup_bot_eq, Snapshot.rk_bot, sub_zero]

lemma convex_mix
    (hh : ∀ t : ℝ, Plays hv (fun x => b x + t) (fun x => h x + t))
    (hg : Plays hv c g) (hm : ∀ i, (m i).Fair) :
    ConvexOn ℝ Set.univ (fun t => j.pressure m (j.mix b c t)) := by
  refine convex_pressure (fun t => (hg.max (hh t)).reports) hm (fun a e => ?_)
  let z := (sheet hv e).take (rollTab c a.val)
  refine (((offer_path hh (fun _ _ _ => (add_sub_assoc ..).symm) a e).convexOn_gap z).add
    (convexOn_const (rk z) convex_univ)).congr ?_
  intro t _
  dsimp only [mix, Pi.add_apply]
  have eq : rollTab (fun x => max (c x) (b x + t)) a.val =
      fun x => max (rollTab c a.val x) (rollTab (fun x => b x + t) a.val x) := by
    ext x
    by_cases hx : x.2 ∈ a.val x.1 <;> simp [rollTab,hx]
  rw [(hg.max (hh t)).seen a e, gap_eq, sub_add_cancel, eq, OrderSheet.Files.take_max, sup_comm]
  · exact Capsule.files_roll (hv e) j.v hg.shadows.top a.prop
  · exact Capsule.files_roll (hv e) j.v (hh t).shadows.top a.prop

lemma rawTail_of_plays
    {b : ℝ → j.price} {h : ℝ → j.sky → ℝ} (hh : ∀ t, Plays hv (b t) (h t))
    (hc : ConvexOn ℝ Set.univ (fun t => j.pressure m (b t))) {x B : ℝ}
    (hs : ∀ d > 0, ∀ e, value hv (h x) e - value hv (h (x-d)) e ≤ d * B) :
    RawTail (fun t => j.pressure m (b t)) x B := by
  have sec := fun d hd => (hh x).transfer m (hh (x-d)) (hs d hd)
  exact ⟨sec, rank_bound hc sec⟩

theorem tail_of_plays
    (hh : ∀ t : ℝ, Plays hv (fun x => b x + t) (fun x => h x + t))
    (hg : Plays hv c g) (hm : ∀ i, (m i).Fair)
    {u B : ℝ}
    (hs : ∀ e, TailLE (env hv (fun x => h x + -u) e) (env hv g e) B) :
    j.Tail m b c u B := by
  refine ⟨fun t => (hg.max (hh t)).regular m, rawTail_of_plays
    (fun t => hg.max (hh t)) (convex_mix hh hg hm) ?_⟩
  intro d hd e
  have a := (hh (-u)).forms e
  have z := a.lower hd.le
  have eq : (fun x => h x + -u - d) = (fun x => h x + (-u - d)) :=
    funext fun _ => add_sub_assoc ..
  rw [eq] at z
  unfold value env
  rw [((hg.forms e).max a).env, ((hg.forms e).max z).env]
  simpa only [clip,gap_eq,sub_sub_sub_cancel_right,sup_comm _ (env hv g e)] using hs e d hd

theorem upper_of_plays
    (hh : ∀ t : ℝ, Plays hv (fun _ => t) (fun _ => t))
    (hm : ∀ i, (m i).Fair)
    {B} (hs : ∀ t e, TailLE (env hv (fun _ => t) e) ⊥ B) :
    j.Upper m B := by
  refine ⟨fun t => (hh t).regular m, fun t => rawTail_of_plays hh
    (convex_shift hh (fun _ _ _ => rfl) hm) ?_⟩
  intro d hd e
  unfold value env
  rw [(((hh t).forms e).lower hd.le).env]
  simpa only [clip,gap_eq,sup_bot_eq,sub_sub_sub_cancel_right] using hs t e d hd

end OAI.NumberTheory.Langlands.LatticeModifications.Program
