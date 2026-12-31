module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossTrack
public import OAI.NumberTheory.Langlands.LatticeModifications.Track.ListenTrack
public import OAI.NumberTheory.Langlands.LatticeModifications.Melody.MelodyLimit
public import OAI.NumberTheory.Langlands.LatticeModifications.Melody.EnamelTune

/-!
# Length law for cross products of tracks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Pairing

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter Depths

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)]
  [∀ i, LocalCore (C i)] {X Y Z : Aerial C} {v : Viewport U}
  {x : ℝ → X.Pic v} {y : ℝ → Y.Pic v}

variable {h : ℝ}

private lemma tends {m : X.Frames v} {B : ℝ} (hx : Track x)
    (hh : 0 ≤ h) (hb : X.Rated v h B m)
    (hs : (X.sound v).Shows m (x h)) {a : ℝ} (ha : a ≤ h) :
    Tendsto (fun i => (Melody.reverse h (v.width_pos i) (X.unit_pos i) (m i).obj).tune a)
      U.f (𝓝 (hx.toMelody.tune a)) := by
  rcases le_total a 0 with h0 | h0
  · simpa only [Melody.tune_nonpos _ h0] using tendsto_const_nhds (x := (0:ℝ))
  have he := hx.slide h (sub_nonneg.mpr ha)
  rw [sub_sub_cancel] at he
  rw [hx.tune, gap, inf_bot_eq, Snapshot.rk_bot, sub_zero, ← he]
  refine ((hs.lower _).tendsto).congr' ?_
  filter_upwards [hb] with i hi
  exact (Melody.reverse_tune _ _ hh hi.killed h0 ha).symm

variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))] (e : Pairing X Y Z)

lemma rk_duo (hx : Track x) (hy : Track y) (h : ℝ) :
    rk (e.duo x y h) = hx.toMelody.duo hy.toMelody h := by
  rcases le_total h 0 with hh | hh
  · rw [e.duo_silence hx hy hh, Snapshot.rk_bot, Melody.duo_nonpos _ _ hh]
  rw [e.duo_nonneg hh]
  obtain ⟨A, m, sm, fm⟩ := hx.film hh le_rfl
  obtain ⟨B, n, sn, fn⟩ := hy.film hh le_rfl
  apply tendsto_nhds_unique (e.shows_raw fm fn sm sn).tendsto
  have hm := Melody.tendsto_duo hh (fun _ => tends hx hh fm sm)
    (fun _ => tends hy hh fn sn) (B := B)
  have hB : 0 ≤ B := (show Y.Gloss v h B (y h) from ⟨_, sn, fn⟩).nonneg
  refine (hm hB ?_).congr' ?_
  · filter_upwards [fn] with i hi
    exact Melody.reverse_bound _ _ (hi.le.trans_eq (mul_comm _ _))
  · filter_upwards [fm, fn] with i hi hj
    change _ = _ / (v.width i * Z.unit i)
    rw [e.unit]
    exact Melody.reverse_duo _ _ (e.iso i) _ hh (v.W_pos _).le hi.killed hj.killed

end OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Pairing
