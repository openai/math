module

public import OAI.NumberTheory.Langlands.Search.Output
public import OAI.NumberTheory.Langlands.Compress
import OAI.NumberTheory.Langlands.Search.RouteFacts
import OAI.Combinatorics.Langlands.RankUltra
import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# Generic compression with fixed source

If search is run from a single fixed lattice, specialize to constant
tests. Given degree comparisons ≥0 (formulated in `Slack`), this already
gives all generic comparison rules.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Search

open Combinatorics.Langlands Probability.Langlands

open Filter

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {I : Type}

/-- Degree comparison. -/
structure Slack (D : Degree L) (E : Degree M) (S : Score L → Score M) : Prop where
  trial {f} : Score.Bounded f → ∀ t : ℝ, ∃ U : M,
    ↑(t * rk U + (S f).mean - (S f).pair (.ind U)) - E U ≤
      ↑((S (D + f.degree).hn ⊓ .constant t).mean)
  neutral {f} : Score.Bounded f → (∀ a, D (f.ge a) = 0) → ∀ a, E ((S f).ge a) = 0

section

omit [Ranked L] [CutOK L] in
lemma sBounded_const {U : UFrame I} {f : Score L} :
    U.SBounded (L := fun _ => L) (fun _ => f) ↔ f.Bounded := by
  simp only [UFrame.SBounded,eventually_const,Score.Bounded]

lemma diagonal {U : UFrame I} (R : RankLimit U (fun _ => L) (fun _ => 1) M) :
    den M = den L ∧
    (∀ f, (R.score (fun _ => f)).law = f.law) ∧
    (∀ f g, (R.score (fun _ => f)).pairLaw (R.score (fun _ => g)) = f.pairLaw g) := by
  let d : RankHom L M := {
    toFun := fun x => R (fun _ => x)
    map_sup' := fun _ _ => map_sup R _ _
    map_inf' := fun _ _ => map_inf R _ _
    map_bot' := map_bot R
    map_top' := map_top R
    scale := 1
    scale_nonneg := zero_le_one
    rk_apply' := fun _ => tendsto_nhds_unique (R.tendsto_rk _) tendsto_const_nhds }
  have e (f) : R.score (fun _ => f) = d.mapScore f :=
    RankLimit.HasScore.score_eq ⟨fun t => (d.mapScore f).gt_le_ge t, fun t => le_rfl⟩
  have h := d.rk_apply ⊤
  have sc : d.scale = 1 := rfl
  simp [sc] at h
  simp [e, sc, den, h]

variable {U : UFrame I}
  {L₀ : Type} [CompleteLattice L₀] [Ranked L₀] [CutOK L₀]
  {R : RankLimit U (fun _ => L) (fun _ => 1) L₀}
  {sig : (I → Score L) → Score M}
  {D : Degree L} {E : Degree M}

lemma SearchSignal.fixed
    (hS : SearchSignal U R.score sig) (dm : den M = den L)
    (k : Slack D E (fun f => sig (fun _ => f))) :
    ∃ c : Compress D E, c.S = (fun f => sig (fun _ => f)) ∧
      c.Rec = (fun f => Good U R.score sig (fun _ => f)) := by
  obtain ⟨-, law, pair⟩ := diagonal R
  have bd {f} (h : Score.Bounded f) : U.SBounded (L := fun _ => L) (fun _ => f) :=
    sBounded_const.mpr h
  refine ⟨{
    S := fun f => sig (fun _ => f)
    Rec := fun f => Good U R.score sig (fun _ => f)
    mass := dm
    inRange := fun h => hS.range (Eventually.of_forall fun _ => h)
    constant := hS.constant
    addConst := fun hf => hS.addConst (bd hf)
    scale := fun hf => hS.scale (bd hf)
    add_le := fun hf hg => hS.superadd (bd hf) (bd hg)
    call := fun {f} hf a => by simpa only [law] using hS.call (bd hf) a
    mono := fun hf hg h e => hS.mono (bd hf) (bd hg)
      (Eventually.of_forall fun _ => Split.ofCompl h) (Eventually.of_forall fun _ => e)
    rec_of_law := fun hf h e => ⟨bd hf,e.trans (law _).symm,
      fun hg => hS.mono (bd hf) hg (Eventually.of_forall fun _ => Split.ofCompl h)⟩
    rec_bounded := fun h => sBounded_const.mp h.bounded
    rec_constant := hS.good_constant
    rec_addConst := fun h => hS.good_addConst h
    rec_scale := fun h => hS.good_scale h
    rec_sup := fun h h' => hS.good_sup h h'
    mono_rec := fun h hg e => h.mono (bd hg) (Eventually.of_forall fun _ => e)
    law := fun h => h.law.trans (law _)
    pairLaw := fun h h' => (hS.pair h h').trans (pair ..)
    sup := fun h h' => hS.sup h h'
    add := fun h h' => hS.add h h'
    neutral := k.neutral
    trial := k.trial }, rfl, rfl⟩

end

variable {d : Setup I}
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)]
  [∀ w, CutOK (S w)]
  {H : ∀ w, Score L → Score (S w)}
  {h : ∀ w, S w → EReal}
  {x : ∀ w : d.Ω, Tray d.g (d.n w.2) L}
  {t : d.Ω → ℝ} (dest : RankLimit d.W (Harbor (L := fun _ => L) d H x) t M)

/-- Reception of a fixed test. -/
def receive (f : Score L) :=
  received (L := fun _ => L) d H x dest (fun _ => f)

/-- Credit certificate for fixed test. -/
structure Award (d : Setup I)
    {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)]
    (H : ∀ w, Score L → Score (S w))
    (h : ∀ w, S w → EReal)
    (x : ∀ w : d.Ω, Tray d.g (d.n w.2) L)
    (f : Score L) : Prop where
  bounded : f.Bounded
  nonneg : 0 ≤ f
  split : Split f
  credit {a b : ℝ} : 0 ≤ a → b < callPayoff f.law a / den L →
    ∃ r > b, Credit (L := fun _ => L) d H h x a (fun _ => f) r

lemma SearchOutput.fixed (O : SearchOutput (L := fun _ => L) d H h x)
    (dm : den M = den L) (pos : 0 < den L) :
    (∀ {f a b}, Score.InRange f a b → (receive dest f).InRange a b) ∧
    ∀ {D E}, Slack D E (receive dest) →
      ∃ c : Compress D E, c.S = receive dest ∧ ∀ f, Award d H h x f → c.Rec f := by
  let : RankUltraBound d.U (fun _ => L) (fun _ => 1) := .of_top
    (Eventually.of_forall fun _ => zero_le_one)
    ⟨den L, Eventually.of_forall fun _ => by simp [den]⟩
  let R := RankUltra.lim d.U (fun _ => L) (fun _ => 1)
  obtain ⟨e,law,-⟩ := diagonal R
  have hR := O.reception R dest (e.trans dm.symm) (e.symm ▸ pos)
  refine ⟨fun hf => hR.signal.range (Eventually.of_forall fun _ => hf), ?_⟩
  intro D E k
  obtain ⟨c,hs,hr⟩ := hR.signal.fixed dm k
  refine ⟨c,hs,?_⟩
  rw [hr]
  intro f hf
  refine hR.of_credit (sBounded_const.mpr hf.bounded)
    (Eventually.of_forall fun _ => hf.nonneg) (Eventually.of_forall fun _ => hf.split)
    (fun a ha b hb => hf.credit ha ?_)
  rwa [e,law] at hb

end OAI.NumberTheory.Langlands.Search
