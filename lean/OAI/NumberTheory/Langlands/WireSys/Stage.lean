module

public import OAI.NumberTheory.Langlands.WireSys.Continuation
import OAI.NumberTheory.Langlands.WireSys.EdgeTight
import OAI.NumberTheory.Langlands.WireSys.Drain

/-!
# Resolving in the ambient

* A realization in a splitting system, by cooling scalar paths.
* Given a resolution of a bundle, it splits in the ambient.
* Provided the resolution is embedded in the ambient, the negative
  slots are asymptotically free.
-/

namespace OAI.NumberTheory.Langlands.WireSys

open Filter Multiplicative
open scoped Ac

universe v

variable {C : Ac.{v}} [Tensor C] {M S T : WireSys C}
    {P : M.Quoted} {a : S.RightAct (Multiplicative ℝ)} {i : S.Emb M}

namespace Quoted.Stage
variable (h : P.Stage a i)
include h

theorem covariant : (P.pull i).Covariant a :=
  fun x t s ↦ ((h.sync x s).fee_eq t).symm

theorem refinable : (P.pull i).Refinable := by
  intro Y x t s
  obtain ⟨y,hy,-⟩ := h.sync x 0 (t+Real.log 2) (1/2)
    ⟨one_half_pos, (half_lt_self one_pos).le⟩
  refine ⟨y, ?_, ?_⟩
  · rw [← i.dist_app, hy]
    exact P.dist_win_le t _
  · rw [Tariff.pull_fee, hy]
    exact P.win_bound t s _

theorem free {Y} (x : S.pred Y) (t : ℝ) :
    P.Free atTop (fun n : ℕ ↦ i (a.act (ofAdd (t-n)) x)) := by
  have he (n : ℕ) := (h.sync x (t-n)).fee_eq ((n : ℝ)-t)
  simp only [sub_add_sub_cancel, sub_self, Emb.comp_app] at he
  exact ((P.decay (i x)).comp
    (tendsto_atTop_add_const_right _ (-t) tendsto_natCast_atTop_atTop)).congr he

public theorem realization
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]
    {X : C} (p : S.Label (X ⊗ₒ X) G) :
    ∃ (B : WireSys C) (_ : B.Independent) (_ : B.Attained) (e : S.Emb B),
      ∀ q : S.Label (X ⊗ₒ X) G, S.IsCocycle X q → B.CanSplit X (e.label q) := by
  obtain ⟨K,-⟩ := h.cool (i.label p) UFrame.omega UFrame.omega_le_atTop
  let φ (n : ℕ) := i.comp (a.act (ofAdd (0-n)))
  have hf {Y} (x : S.pred Y) : P.Free UFrame.omega.f (fun n ↦ φ n x) :=
    Tendsto.mono_left (h.free x 0) UFrame.omega_le_atTop
  let l := K.V.lift (K.Q.lift φ) (fun x ↦ K.tight _ (hf x).tight)
  have hw {Y} (x : S.pred Y) : K.W.mem ((K.g.comp l) x) :=
    (K.free_test _ (l x) rfl).mp (hf x)
  refine ⟨_, K.indepB, K.attainedB, K.g.comp l, fun q hq ↦ ?_⟩
  obtain ⟨u,hu,-⟩ := K.splitW (hq.emb (K.g.comp l)) (fun _ ↦ hw _)
  exact ⟨u,hu⟩

end Quoted.Stage

namespace Resolution

open MeasureTheory.Langlands

attribute [local instance 90] polishSpace_of_lc

variable [S.Independent] [S.Attained] [T.Independent] [T.Attained]
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]
  {f : S.Emb T} {X : C} (R : Resolution a f X G)
  (eff : EffectiveTheorem.{v}) (k : P.Stage a i)

include k

omit [S.Independent] [S.Attained] in
theorem free_edge (t : ℝ) (D : Set G) :
    P.Free atTop (fun n : ℕ ↦ (i.label (R.edge (t-n) (t-n))).cell D) := by
  have he (r : ℝ) : (i.label (R.edge r r)).cell D =
      i (a.act (ofAdd r) ((R.edge 0 0).cell D)) := by
    conv_lhs => rw [← zero_add r, ← R.act_edge]
    rfl
  simp_rw [he]
  exact k.free _ _

include eff

theorem tight_offset (t : ℝ) (D : Set G) :
    P.Tight atTop (fun n : ℕ ↦ (i.label (R.edge t (t-n))).cell D) := by
  intro ε hε
  obtain ⟨b,hb⟩ := R.tight_edge k.covariant eff k.refinable D ε hε
  refine ⟨b+t, .of_forall fun n ↦ ?_⟩
  beta_reduce
  rw [sub_eq_add_neg, add_comm t _, show R.edge t (-↑n+t) =
      (a.act (ofAdd t)).label (R.edge 0 (-n)) by rw [R.act_edge, zero_add]]
  exact ((k.sync ((R.edge 0 (-n)).cell D) t).fee_eq b).symm.le.trans (hb n)

public theorem canSplit :
    M.CanSplit X (i.label (R.edge 0 0)) :=
  Tariff.CanCool.splits k.cool _ _ _
    (fun n ↦ (R.balanced (0-n)).emb i)
    (fun n ↦ (i.law_label _).trans (R.law_edge 0 (0-n)))
    (fun _ ↦ (R.connects ..).emb i)
    (R.free_edge k 0)
    (R.tight_offset eff k 0)

public theorem free_slot [M.Independent] [M.Complete] (j : T.Emb M) (hj : j.comp f = i)
    (t : ℝ) (D : Set G) :
    P.Free atTop (fun n : ℕ ↦ j ((R.slot (t-n)).cell D)) := by
  have he r s : (j.label (R.slot r)).cross (j.label (R.slot s)) = i.label (R.edge r s) := by
    rw [← hj, Emb.comp_label, R.label_edge, Emb.label_cross]
  refine Tariff.CanCool.free k.cool ((j.mass_eq X) ▸ R.pos) (j.label (R.slot t))
    (fun n ↦ j.label (R.slot (t-n))) (fun n ↦ (j.law_label _).trans (R.law_slot _)) ?_ ?_ ?_ ?_ D
  · intro n; rw [he, Emb.law_label, R.law_edge]
  · intro n; rw [Meter.edge, he, Emb.law_label, R.law_edge]
  · simp only [Meter.edge, he]
    exact R.free_edge k t
  · simp only [he]
    exact R.tight_offset eff k t

end OAI.NumberTheory.Langlands.WireSys.Resolution
