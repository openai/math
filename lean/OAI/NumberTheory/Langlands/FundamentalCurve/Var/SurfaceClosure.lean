module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Surface
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Fare
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Bridge
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Weaker
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.UpperLip
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Lip.Lip
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Calculus

/-!
# Surface theorem

Weight independence & Lipschitz for PPE by bridges and monotonicity
of drops; then for templates by exposing pins. Strict legal comparisons
lift to bridges, giving monotonicity.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

open Topology Filter
namespace Arc
variable (D)

section
variable {T : Rule (Panel D.P A) E}

private lemma controlled (ht : Rule.PPE D.S D.B T) : D.Controlled T := by
  induction ht with
  | full c E =>
    exact .exact_of _ (Lip.mul (D.fare_lip c) (Lip.const (len N E)))
      (fun i h => D.weight_full (m := Panel D.P A) c i h E)
  | mark c a =>
    exact .exact_of _ (D.prize_lip c (select a))
      (fun i h => D.weight_mark (m := Panel D.P A) c i h a)
  | bot => exact .bot
  | amplify _ _ ih => exact ih.amplify _
  | sortLo f hx hy ih ig =>
    exact (Controlled.sort (hx.structural D.scene D.badge)
      (hy.structural D.scene D.badge) ih ig f).1
  | sortHi f hx hy ih ig =>
    exact (Controlled.sort (hx.structural D.scene D.badge)
      (hy.structural D.scene D.badge) ih ig f).2

variable {D}
variable {i : (Panel D.P A).Emb m} {j : (Panel D.P A).Emb n}
  {g : M.Sq A.pos → ℝ} {X Y Z : M.Sq A.pos}

private lemma span_est (ht : Rule.Structural D.S T) (hg : D.Budgets T g)
    (hi : D.At i X) (hj : D.At j Z) (s : D.Span i j Z) :
    T.weight D.S j ≤ T.weight D.S i ∧
    T.weight D.S i - T.weight D.S j ≤ g X - g Z := by
  obtain ⟨d, p, q, e, hp⟩ := s
  have hq := hp
  rw [e] at hq
  have u := D.weaker i p hp.green
  have v := D.weaker j q hp.green
  have f := hg i _ hi.green hp.green u
  have k := hg j _ hj.green hp.green v
  rw [hi.cov, hp.cov] at f
  rw [hj.cov, hq.cov, sub_self] at k
  have eq := le_antisymm (sub_nonpos.mp k) (v _ ht)
  rw [eq, ← e]
  exact ⟨u _ ht, f⟩

private lemma upper (ht : Rule.Structural D.S T) (hg : D.Budgets T g)
    (hi : D.At i X) (hj : D.At j Y) (hx : M.PD (Z-X)) (hy : M.PD (Z-Y)) :
    T.weight D.S i - T.weight D.S j ≤ g X - g Z := by
  obtain ⟨_, _, hk, s, t⟩ := D.bridge hi hj hx hy
  exact le_trans (sub_le_sub_left (span_est ht hg hj hk t).1 _)
    (span_est ht hg hi hk s).2

end

private lemma mass_at (T : Rule m E) {X} (hx : D.Legal m X) :
    ∃ n, ∃ i : m.Emb n, D.At i X ∧ T.weight D.S i = D.mass T X := by
  obtain ⟨n, i, h⟩ := D.exists_at hx
  have z : ∃ z, ∃ n, ∃ i : m.Emb n, D.At i X ∧ T.weight D.S i = z :=
    ⟨_, n, i, h, rfl⟩
  exact Classical.epsilon_spec z

variable {D}

private lemma panel_weight {T : Rule (Panel D.P A) E} (ht : Rule.PPE D.S D.B T)
    {X} {i : (Panel D.P A).Emb m} (hx : D.Legal (Panel D.P A) X) (hi : D.At i X) :
    T.weight D.S i = D.mass T X := by
  obtain ⟨_, j, hj, eq⟩ := mass_at D T hx
  obtain ⟨g, hl, hg⟩ := controlled D ht
  rw [← eq]
  have h := ht.structural D.scene D.badge
  apply le_antisymm <;> apply sub_nonpos.mp <;>
    apply ModeAlg.le_zero_of_upper hl hx.margin.hermitian
  · exact fun _ e => upper h hg hi hj e e
  · exact fun _ e => upper h hg hj hi e e

private lemma panel_lip {T : Rule (Panel D.P A) E} (ht : Rule.PPE D.S D.B T) :
    LocallyLipschitzOn {X | D.Legal (Panel D.P A) X} (D.mass T) := by
  obtain ⟨g, hl, hg⟩ := controlled D ht
  refine ModeAlg.lip_of_upper (fun _ hx => hx.margin.hermitian) hl ?_
  intro X hx Y hy Z p q
  obtain ⟨_, i, hi, ei⟩ := mass_at D T hx
  obtain ⟨_, j, hj, ej⟩ := mass_at D T hy
  rw [← ei, ← ej]
  exact upper (ht.structural D.scene D.badge) hg hi hj p q

variable {X Y : M.Sq m.A.pos} {T : Rule m E}

private abbrev pre (D : Arc M N) (m : Machine D.P) (X : M.Sq m.A.pos) :=
  M.undo X (D.L.queries m.pins)

private lemma legal_pre (hx : D.Legal m X) :
    D.Legal (Panel D.P m.A) (pre D m X) :=
  (D.legal_panel _).mpr hx.margin.undo_gt_eye

private lemma fare_pre (hx : D.Legal m X) :
    D.L.fare m.pins (pre D m X) ≠ 0 :=
  (D.fare_pos hx.spread (hx.margin.pd.resp_undo _)).ne'

private lemma weight_eq (ht : D.Formula T) (hx : D.Legal m X)
    {i : m.Emb n} (hi : D.At i X) :
    T.weight D.S i =
      D.mass (T.exposeAt (.refl _)) (pre D m X) / D.L.fare m.pins (pre D m X) := by
  obtain ⟨_, j, s, e⟩ := i.fill_split
  rw [← e] at hi
  have h := (D.at_iso ..).mp hi
  have h' := (hx.at_fill j).mp h
  rw [← panel_weight (ht.expose _) (legal_pre hx) h', ← e, Rule.weight_iso _ D.scene ht.natural,
      Rule.exposeAt, D.weight_curry _ _ h.green, h'.cov]
  exact (mul_div_cancel_left₀ _ (fare_pre hx)).symm

private lemma mass_eq (ht : D.Formula T) (hx : D.Legal m X) :
    D.mass T X =
      D.mass (T.exposeAt (.refl _)) (pre D m X) / D.L.fare m.pins (pre D m X) := by
  obtain ⟨_, _, h, eq⟩ := mass_at D T hx
  exact eq.symm.trans (weight_eq ht hx h)

private lemma weight (ht : D.Formula T) (hx : D.Legal m X)
    {i : m.Emb n} (hi : D.At i X) :
    D.mass T X = T.weight D.S i :=
  (mass_eq ht hx).trans (weight_eq ht hx hi).symm

private lemma lip (ht : D.Formula T) :
    LocallyLipschitzOn {X | D.Legal m X} (D.mass T) := by
  have p : LocallyLipschitzOn {X | D.Legal m X} (pre D m) :=
    Lip.smooth fun _ h => M.smooth_undo contDiffAt_id contDiffAt_const h.margin.pd
  exact Lip.congr (Lip.div
    (Lip.comp (panel_lip (ht.expose (.refl _))) p (fun _ hx => legal_pre hx))
    (Lip.comp (D.fare_lip _) p (fun _ hx => (legal_pre hx).margin.hermitian))
    (fun _ hx => fare_pre hx))
    (fun _ hx => (mass_eq ht hx).symm)

private lemma strict_anti (ht : D.Formula T) (hx : D.Legal m X)
    (hy : D.Legal m Y) (h : M.PD (Y-X)) : D.mass T Y ≤ D.mass T X := by
  obtain ⟨_, _, i, j, u, v⟩ := D.strict hx hy h
  rw [weight ht hx u, weight ht hy v]
  exact D.weaker i j v.green T (Rule.Template.structural D.scene D.badge ht)

private lemma anti (ht : D.Formula T) (hx : D.Legal m X)
    (hy : D.Legal m Y) (h : M.PSD (Y-X)) : D.mass T Y ≤ D.mass T X := by
  let f := fun t : ℝ => t • M.eye _ + Y
  have legal {t} (ht : 0 < t) : D.Legal m (f t) :=
    hy.mono (by unfold f; rw [add_sub_cancel_right]; exact (M.pd_eye.smul ht).psd)
  have tf : Tendsto f (𝓝[>] 0) (𝓝[{Z | D.Legal m Z}] Y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [f] using (show Continuous f by fun_prop).continuousWithinAt
        (x := 0) (s := Set.Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with _ h using legal h
  apply le_of_tendsto (((lip ht).continuousOn Y hy).tendsto.comp tf)
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact strict_anti ht hx (legal ht') (by
    unfold f; rw [add_sub_assoc]; exact (M.pd_eye.smul ht').add h)

end Arc

theorem surfaceClosure : SurfaceTheorem := by
  refine ⟨fun D => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact D.exists_at
  · exact fun hx hi ht => Arc.weight ht hx hi
  · exact Arc.lip
  · exact Arc.anti

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
