module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Close
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Hull
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.AmbientUnion
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BandReadings
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop

/-!
# Closure of localized points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Core

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

open AmbientSpace

variable [AmbientSpace.AmbientFacts]

omit [A.FlagInterpolation] [A.Fold] [AmbientFacts] in
lemma close_lives {a : Bond} {S : ℝ} {x : AmbientSpace A t ι} (h : x.Close a S) : x.Lives := by
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨n,k,g⟩ := ((a.ready_eventually S).and (a.tendsto_fee.eventually_lt_const he)).exists
  obtain ⟨y,_,d⟩ := h n k
  exact ⟨_,Set.mem_iUnion.mpr ⟨_,y,rfl⟩, d.trans_lt g⟩

lemma close_dist {a : Bond} {S : ℝ} {x : StateSpace A t ι} (h : x.Close a S) {n : ℕ} (hn : a.Ready S n)
      {B : DigitBand ι} (hB : radial n ≤ B) :
    dist x.val (AmbientSpace.embed t (x.restrict B)) ≤ 2 * a.fee n := by
  obtain ⟨y,_,d⟩ := h n hn
  refine (dist_triangle _ (embed t y) _).trans ?_
  rw [← embed_grow hB y, dist_embed, two_mul, embed_grow, restrict]
  rw [← restrict_ge_embed hB y]
  exact add_le_add d ((dist_restrict B (embed_lives _) (close_lives h)).trans ((dist_comm ..).trans_le d))

variable [Arena.Facts]

omit [A.FlagInterpolation] [A.Fold] [AmbientFacts] in
lemma caps_body {X : Type} [AddCommGroup X] [Alphabet X] (t : Therm) :
    StateHull {x : A X | Arena.Caps t.l t.u x} :=
  ⟨Arena.isClosed_caps _ _, fun _ a _ b => Arena.Caps.chord a b,
    Arena.caps_wCenter, ⟨_, Arena.caps_anchor A le_rfl t.le⟩⟩

lemma close_disk (a : Bond) (S : ℝ) : DiskClosed {x : AmbientSpace A t ι | x.Close a S} := by
  refine DiskClosed.all fun n => DiskClosed.all fun _ => ?_
  have h := ((caps_body t).image
    (isometry_embed (A := A) (t := t) (radial n : DigitBand ι))
    (wMap_embed _)).tube (a.fee_nonneg n)
  simpa using h.disk

lemma close_disk' (a : Bond) (S : ℝ) : DiskClosed {x : StateSpace A t ι | x.Close a S} :=
  (close_disk a S).preimage isometry_val wMap_val

lemma isClosed_close (a : Bond) (S : ℝ) : IsClosed {x : StateSpace A t ι | x.Close a S} := by
  exact (close_disk' a S).closed

lemma geoconvex_close (a : Bond) (S : ℝ) : Geoconvex {x : StateSpace A t ι | x.Close a S} := by
  exact (close_disk' a S).geoconvex

lemma wClosed_close (a : Bond) (S : ℝ) : WClosed {x : StateSpace A t ι | x.Close a S} := by
  exact (close_disk' a S).wClosed

variable [HeatFacts] [WarmBoundLaw]

lemma carrier_eq : carrier A t ι = AmbientSpace.padSet A t ι := by
  unfold carrier
  refine ite_eq_left ?_
  have ne : {x : AmbientSpace A t ι | x.Localized}.Nonempty := by
    obtain ⟨a,h⟩ := warm_bounds (ι := ι) t.width
    have g := h le_rfl (heats_step (A := A) (t := t) 0)
    exact ⟨_, AmbientSpace.Close.localized g.1⟩
  let s (a : Bond) := {x : AmbientSpace A t ι | x.Close a 1}
  have m : Monotone s := fun _ _ h _ hx => AmbientSpace.Close.mono hx h
  have e : {x : AmbientSpace A t ι | x.Localized} = ⋃ a, s a := by
    ext x; rw [Set.mem_iUnion]; rfl
  rw [padSet, e]
  exact StateHull.closeUnion m.directed_le (fun i => (close_disk i 1).body) (e ▸ ne)

lemma dense_localized : Dense {x : StateSpace A t ι | x.Localized} := by
  intro x
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  have h := x.mem
  rw [carrier_eq] at h
  obtain ⟨y,g,d⟩ := Metric.mem_closure_iff.mp h _ he
  exact ⟨mk y (AmbientSpace.Localized.mem g), g, d⟩

lemma lives (x : StateSpace A t ι) : x.val.Lives := by
  have h := x.mem
  rw [carrier_eq] at h
  exact closure_minimal (s := {x | AmbientSpace.Localized x})
    (fun _ ⟨_,g⟩ => close_lives g) body_ambient.closed h

lemma lipschitz_restrict (B : DigitBand ι) : LipschitzWith 1 (restrict B : StateSpace A t ι → _) := by
  exact LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact dist_restrict _ (lives x) (lives y)

lemma tendsto_restrict (x : StateSpace A t ι) :
    Tendsto (fun B => AmbientSpace.embed t (x.restrict B)) atTop (𝓝 x.val) := by
  exact AmbientSpace.tendsto_restrict (lives x)

lemma tendsto_rho (x : StateSpace A t ι) :
    Tendsto (fun n => AmbientSpace.embed t (x.rho n)) atTop (𝓝 x.val) := by
  exact AmbientSpace.tendsto_rho (lives x)

variable [DigitBand.CropFacts]

lemma caps_restrict (B : DigitBand ι) (x : StateSpace A t ι) : Arena.Caps t.l t.u (x.restrict B) := by
  let s : Set (StateSpace A t ι) := restrict B ⁻¹' {y : A (Labels B) | Arena.Caps t.l t.u y}
  have c : IsClosed s :=
    (Arena.isClosed_caps _ _).preimage (lipschitz_restrict B).continuous
  refine closure_minimal ?_ c (dense_localized x)
  rintro x ⟨a,h⟩
  apply (Arena.isClosed_caps ..).closure_subset
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨n,⟨k,j⟩,g⟩ := (((a.ready_eventually 1).and B.eventually_radial).and
    (a.tendsto_fee.eventually_lt_const he)).exists
  obtain ⟨y,hy,d⟩ := h n k
  refine ⟨(embed t y).restrict B, ?_, (dist_restrict _ (lives x) (embed_lives _)).trans_lt
    (d.trans_lt g)⟩
  rw [restrict_le_embed j]
  exact DigitBand.caps_crop _ hy

end Core

theorem CoreLaw.of_prerequisites [Arena.Facts] [AmbientSpace.AmbientFacts] [HeatFacts]
    [WarmBoundLaw] [DigitBand.CropFacts] : CoreLaw where
  carrier_eq := Core.carrier_eq
  dense_localized := Core.dense_localized
  lives := Core.lives
  lipschitz_restrict := Core.lipschitz_restrict
  caps_restrict := Core.caps_restrict
  tendsto_restrict := Core.tendsto_restrict
  tendsto_rho := Core.tendsto_rho

theorem CloseLaw.of_prerequisites [Arena.Facts] [AmbientSpace.AmbientFacts] : CloseLaw where
  close_dist := Core.close_dist
  isClosed_close := Core.isClosed_close
  geoconvex_close := Core.geoconvex_close
  wClosed_close := Core.wClosed_close

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
