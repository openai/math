module

import Mathlib.Topology.Algebra.Module.Cardinality
public import OAI.NumberTheory.ShaFiniteness.Tape.Profile

/-!
# Stability in histories

If the constraints are on admissible cuts and those cuts undergo approximation, HN optimizers
at continuity thresholds converge to the greatest optimizer.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {D : Script} {S : Square D} (t : Tape S)

/-- Regular delay for the history. -/
def Regular (B : t.Hist) (s : ℝ) : Prop := ContinuousAt (t.hn B) s

/-- Convergence of move cut substitutions. -/
structure Approx (B : t.Hist) {ι : Type*} (f : ι → t.Cut → t.Cut) (l : Filter ι) : Prop where
  adm : B.On t.Adm
  adm' (i) : (B.instCut (f i)).On t.Adm
  limit : B.On fun X => Tendsto (fun i => f i X) l (𝓝 X)

theorem exists_approx {B : t.Hist} {P : t.Cut → Prop} (hp : ∀ X, P X → t.Adm X)
    (hB : B.On fun X => X ∈ closure {Y | P Y}) :
    ∃ f : ℕ → t.Cut → t.Cut, t.Approx B f atTop ∧ ∀ i, (B.instCut (f i)).On P := by
  classical
  have all (X : t.Cut) : ∃ g : ℕ → t.Cut, X ∈ closure {Y | P Y} →
      (∀ i, P (g i)) ∧ Tendsto g atTop (𝓝 X) := by
    by_cases hx : X ∈ closure {Y | P Y}
    · obtain ⟨g,hg⟩ := mem_closure_iff_seq_limit.mp hx
      exact ⟨g,fun _ => hg⟩
    · exact ⟨fun _ => X,fun h => (hx h).elim⟩
  choose g hg using all
  have him (i) : (B.instCut fun X => g X i).On P :=
    (History.on_instCut ..).mpr (hB.imp fun X h => (hg X h).1 i)
  exact ⟨_,⟨hB.imp (fun _ h => closure_minimal (fun X => hp X) t.isClosed_adm h),
    (fun i => (him i).imp hp),hB.imp fun X h => (hg X h).2⟩,him⟩

variable [t.Valid]

theorem countable_irregular (B) : {s | ¬ t.Regular B s}.Countable :=
  (t.delay_good B).countable

theorem dense_regular (B) : Dense {s | t.Regular B s} := by
  simpa only [Set.compl_ofPred,not_not] using (t.countable_irregular B).dense_compl ℝ

theorem exists_regular_chain (B) (s) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝[>] s) ∧ (∀ n, s < v n) ∧ ∀ n, t.Regular B (v n) := by
  have h : Set.Ioi s ⊆ closure (Set.Ioi s ∩ {r | t.Regular B r}) :=
    fun r hr => isOpen_Ioi.inter_closure ⟨hr,t.dense_regular B r⟩
  have h' : s ∈ closure (Set.Ioi s ∩ {r | t.Regular B r}) :=
    closure_minimal h isClosed_closure (by simp)
  obtain ⟨v,hv,hl⟩ := mem_closure_iff_seq_limit.mp h'
  exact ⟨v,tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall fun n => (hv n).1⟩,
    fun n => (hv n).1,fun n => (hv n).2⟩

variable {t} {B : t.Hist}

theorem Opt.eq_hn {s X} (h : t.Opt B s X) (hr : t.Regular B s) :
    X = t.hn B s :=
  (t.delay_good B).eq_of_continuousAt hr h

namespace Approx

variable {ι : Type*} {f : ι → t.Cut → t.Cut} {l : Filter ι}
variable (h : t.Approx B f l)
include h

theorem eventually_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (∀ w, dist (t.sol (B.instCut (f i)) w) (t.sol B w) < ε) ∧
      (∀ X, |t.deg (B.instCut (f i)) X - t.deg B X| < ε) := by
  obtain ⟨δ,hδ,k⟩ := t.close_history h.adm hε
  have ev : ∀ᶠ i in l, ∀ m ∈ {m | m ∈ B}, dist (f i m.X) m.X < δ :=
    (eventually_all_finite B.finite_toSet).mpr fun m hm => (Metric.tendsto_nhds.mp (h.limit m hm)) δ hδ
  exact ev.mono fun i hi => k (f i) fun m hm => ⟨(History.on_instCut ..).mp (h.adm' i) m hm,hi m hm⟩

theorem tendsto_sol (w) :
    Tendsto (fun i => t.sol (B.instCut (f i)) w) l (𝓝 (t.sol B w)) :=
  Metric.tendsto_nhds.mpr fun _ hε => (h.eventually_close hε).mono fun _ k => k.1 w

theorem tendsto_deg (X) :
    Tendsto (fun i => t.deg (B.instCut (f i)) X) l (𝓝 (t.deg B X)) :=
  Metric.tendsto_nhds.mpr fun _ hε => (h.eventually_close hε).mono fun _ k => k.2 X

theorem tendsto_opt {s} (hr : t.Regular B s) {F : ι → t.Cut}
    (hF : ∀ᶠ i in l, t.Opt (B.instCut (f i)) s (F i)) :
    Tendsto F l (𝓝 (t.hn B s)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,k⟩ := (t.delay_good B).stable hr hε
  filter_upwards [h.eventually_close (half_pos hδ),
    (h.tendsto_sol s).len.eventually_const_lt
      (show len (t.sol B s) - δ/2 < _ by linarith), hF] with i hi hs hF
  exact k _ hF.small
    (show len (t.sol B s) - (t.deg B (F i) + s * len (F i)) < δ by
      linarith [hF.eq,(abs_lt.mp (hi.2 (F i))).2])

theorem tendsto_hn {s} (hr : t.Regular B s) :
    Tendsto (fun i => t.hn (B.instCut (f i)) s) l (𝓝 (t.hn B s)) :=
  h.tendsto_opt hr (Eventually.of_forall fun _ => t.opt_hn _ _)

end Approx
end OAI.NumberTheory.ShaFiniteness.Tape
