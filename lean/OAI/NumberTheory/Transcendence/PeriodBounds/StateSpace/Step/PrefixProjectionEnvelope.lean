module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.PrefixProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.PrefixProjectionAnnularComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.PrefixProjectionSpin
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Surface
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SliceTail

/-!
# Envelope for the rotor orbit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Sun

open Rotor DigitBand
variable [Digit]

section
variable {A : Arena} [A.Fold] {t : Therm} {ι : Type} [Finite ι]

lemma split_fold (k : ℕ) {B : DigitBand ι} {s : Tail} {j : ℤ} {d : ℝ}
    {x : A (Labels (B.rowsBand k))}
    (h : (B.rowsBand k).Split t s j x d) :
    B.Split t s j (B.fold 0 k x) (d / √2 ^ k) := by
  cases s with
  | low =>
    let p := B.cut (fun _ => j)
    change (p.pull Prod.snd).SplitsLow t x d at h
    obtain ⟨y,hy⟩ := h
    refine ⟨DigitBand.fold _ 0 k y, ?_⟩
    rw [← fold_anchor _ 0 k, ← Parts.fold_splice, DigitBand.dist_fold]
    exact div_le_div_of_nonneg_right hy (by positivity)
  | high =>
    let p := B.cut (fun _ => j)
    change (p.pull Prod.snd).SplitsHigh t x d at h
    obtain ⟨y,hy⟩ := h
    refine ⟨DigitBand.fold _ 0 k y, ?_⟩
    rw [← fold_anchor _ 0 k, ← Parts.fold_splice, DigitBand.dist_fold]
    exact div_le_div_of_nonneg_right hy (by positivity)

variable [A.FlagInterpolation] [AmbientSpace.AmbientFacts] [CoreFacts]

lemma shell {x : StateSpace A t ι} {a : Bond} {j : ℤ} {C : ℝ}
    (h : ∀ i : ℕ, ∀ ε > 0, ∀ᶠ n in atTop,
      dist (x.rho n) ((radial n).step A t 0) ≤ C + ε ∧
      (radial n).Split t .low (j-i) (x.rho n) (a.fee i + ε) ∧
      (radial n).Split t .high i (x.rho n) (a.fee i + ε)) :
    x.Tails a .low j ∧ x.Tails a .high 0 ∧ dist x.val (AmbientSpace.step A t ι 0) ≤ C := by
  have get (B : DigitBand ι) (i : ℕ) (ε : ℝ) (he : 0 < ε) :=
    ((eventually_radial B).and ((Metric.tendsto_nhds.mp (tendsto_rho x) ε he).and (h i ε he))).exists
  refine ⟨fun B i _ => split_limsup (fun D ε he => ?_) B,
           fun B i _ => split_limsup (fun D ε he => ?_) B, ?_⟩
  · obtain ⟨n, hn, l, -, s, -⟩ := get D i ε he
    exact ⟨_, hn, x.rho n, (dist_comm ..).trans_le l.le, s⟩
  · obtain ⟨n, hn, l, -, -, s⟩ := get D i ε he
    exact ⟨_, hn, x.rho n, (dist_comm ..).trans_le l.le, by simpa [Tail.cut]⟩
  · refine le_of_forall_pos_le_add fun ε he => le_of_tendsto
      ((tendsto_rho x).dist (AmbientSpace.tendsto_rho (AmbientSpace.step_lives 0))) ?_
    filter_upwards [h 0 ε he] with n hn
    rw [AmbientSpace.dist_embed, AmbientSpace.rho, AmbientSpace.restrict_step]
    exact hn.1

end

variable [Arena.Facts] [Arena.ReynoldsFact] [AmbientSpace.AmbientFacts]
    [CoreFacts] [TensorFacts] [WarmFacts] [ActionFacts] [AmbientSpace.FoldBaseFacts]
    [FoldFacts] [Rotation]

lemma envelope (ι : Type) [Fintype ι] [DecidableEq ι] (w : ℝ) :
    ∃ (a : Bond) (C : ℝ), ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm},
      t.width ≤ w → ∀ {r : Lights ι}, NaturalPrefixActions r →
        ∀ {R : ℕ} {v : A (innerLabels ι R)}, Heats t v →
          ∀ k, ∀ g ∈ r k, MaxwellEstimates a C v (spin 0 k g (warm t v)) := by
  obtain ⟨a,C,h⟩ := Rotation.rotation ι w
  obtain ⟨b,T⟩ := tails_close (ι := ι) a 2
  refine ⟨a+b,C,?_⟩
  intro A _ _ t hw r hr R v hv k g hg
  suffices (_ ∧ _ ∧ _) from
    ⟨(T (by push_cast; linarith only [le_max_right (1:ℝ) (R+1)])
       (by push_cast; positivity) this.1 this.2.1).mono (a.add_right b),
     Stop.weaken this.1 (a.add_left b), Stop.weaken this.2.1 (a.add_left b), this.2.2⟩
  refine shell (a := a) (fun i ε he => ?_)
  have d := ray_det hr hg
  have batch := batch_code d
  have ne : 0 < √2 ^ k := by positivity
  filter_upwards [
    h hw hv _ g (ray_rotate hr hg) batch i (ε/4 * √2 ^ k) (by positivity),
    (spin_limit hv d batch).near.eventually_lt_const (show 0 < ε/4 from by positivity)]
    with n hn hl
  obtain ⟨y,e⟩ := ((radial n).fold 0 k).surjective ((spin 0 k g (warm t v)).rho n)
  rw [← e, DigitBand.dist_fold, div_lt_iff₀ ne] at hl
  have yc : Arena.Caps t.l t.u y := by
    rw [← caps_fold (radial n) 0 k, e]
    exact caps_restrict ..
  obtain ⟨p,q,r⟩ := hn y hl.le yc
  rw [StateBlocks.sqrt_card] at p q r
  have arith (v : ℝ) : (√2 ^ k * v + 4 * (ε/4 * √2 ^ k)) / √2 ^ k = v + ε := by
    rw [div_eq_iff ne.ne']
    ring
  rw [← e, ← arith (a.fee i)]
  refine ⟨?_, split_fold k q, split_fold k r⟩
  rw [← fold_step _ 0 k, DigitBand.dist_fold, ← arith]
  exact div_le_div_of_nonneg_right (p.trans (by gcongr; norm_num)) ne.le

end Sun

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
