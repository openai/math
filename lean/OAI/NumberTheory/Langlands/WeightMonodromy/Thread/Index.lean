module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Scale
public import OAI.NumberTheory.Langlands.Bose.Space

/-!
# Thermal indexing for the seam

The frame `omega` looks first at a positive thermal depth `b` tending to infinity, then
at the scale parameter `n` along `u`. More precisely there is an auxiliary innermost
parameter, a finite set `sites` exhausting the ball of radius √(zoom n). It is
used to accommodate tags at a common set of positions at each end of the connector;
all ordinary readings may ignore it.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Filter Topology Classical

/-- Thermal experiment. -/
structure Index where
  n : ℕ
  b : ℝ
  sites : Finset Space
  b_pos : 0 < b
  zero_mem : (0 : Space) ∈ sites
  sites_bound : ∀ z ∈ sites, ‖z‖ ≤ Real.sqrt (zoom n)

namespace Index

def s (i : Index) : ℝ := zoom i.n
def N (i : Index) : ℕ := reps i.n

lemma s_pos (i : Index) : 0 < i.s := zoom_pos i.n
lemma N_pos (i : Index) : 0 < i.N := reps_pos i.n
lemma cast_N (i : Index) : (i.N : ℝ) = i.s ^ 2 := cast_reps i.n

/-- Adjoin zero, truncate sites to ball. -/
def make (n : ℕ) (b : ℝ) (t : Finset Space) : Index where
  n := n
  b := max b 1
  sites := (insert 0 t).filter (fun z => ‖z‖ ≤ Real.sqrt (zoom n))
  b_pos := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  zero_mem := by simp
  sites_bound _ hz := (Finset.mem_filter.mp hz).2

end Index

def omega : UFrame Index :=
  ⟨u.ultra.bind fun n => (Ultrafilter.of atTop).bind fun b =>
    (Ultrafilter.of atTop).map (Index.make n b)⟩

lemma omega_of_make {P : Index → Prop}
    (h : ∀ᶠ n in u.f, ∀ᶠ b in atTop, ∀ᶠ t in atTop, P (Index.make n b t)) :
    ∀ᶠ i in omega.f, P i := by
  change ∀ᶠ n in u.f, ∀ᶠ b in (Ultrafilter.of (atTop : Filter ℝ) : Filter ℝ),
    ∀ᶠ t in (Ultrafilter.of (atTop : Filter (Finset Space)) : Filter (Finset Space)), P (Index.make n b t)
  exact h.mono fun _ hn => (hn.filter_mono (Ultrafilter.of_le _)).mono fun _ hb =>
    hb.filter_mono (Ultrafilter.of_le _)

lemma omega_of_nb {P : ℕ → ℝ → Prop} (h : ∀ᶠ n in u.f, ∀ᶠ b in atTop, P n b) :
    ∀ᶠ i in omega.f, P i.n i.b := by
  apply omega_of_make
  filter_upwards [h] with n hn
  filter_upwards [hn, eventually_ge_atTop 1] with b hb hb'
  exact Eventually.of_forall fun _ => show P n (max b 1) by rwa [max_eq_left hb']

lemma tendsto_n : Tendsto Index.n omega.f u.f :=
  fun s hs => omega_of_nb (P := fun n _ => n ∈ s)
    (mem_of_superset hs fun _ hn => Eventually.of_forall fun _ => hn)

lemma tendsto_b : Tendsto Index.b omega.f atTop :=
  fun s hs => omega_of_nb (P := fun _ b => b ∈ s) (Eventually.of_forall fun _ => hs)

lemma tendsto_s : Tendsto Index.s omega.f atTop := tendsto_zoom.comp tendsto_n

lemma tendsto_N : Tendsto Index.N omega.f atTop := tendsto_reps.comp tendsto_n


def toOuter : omega.Reindex u := ⟨Index.n, tendsto_n⟩

instance : omega.CI := toOuter.ci

/-- Eventual availability of requested record positions. -/
lemma sites_cover (t : ℕ → ℝ → Finset Space) :
    ∀ᶠ i in omega.f, ∀ z ∈ t i.n i.b, ‖z‖ ≤ Real.sqrt i.s → z ∈ i.sites := by
  apply omega_of_make
  refine Eventually.of_forall fun n => Eventually.of_forall fun b => ?_
  filter_upwards [eventually_ge_atTop (t n (max b 1))] with t' ht'
  intro z hz h
  exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (ht' hz), h⟩

/-- Iterated limit principle. -/
lemma tendsto_of_iterated {α : Type*} [TopologicalSpace α] {f : ℕ → ℝ → α} {g : ℕ → α}
    {x : α} (h : Tendsto g u.f (𝓝 x))
    (h' : ∀ᶠ n in u.f, Tendsto (f n) atTop (𝓝 (g n))) :
    Tendsto (fun i => f i.n i.b) omega.f (𝓝 x) := by
  intro s hs
  apply omega_of_nb (P := fun n b => f n b ∈ s)
  filter_upwards [h', h.eventually (eventually_eventually_nhds.mpr hs)] with n hf hg
  exact hf hg

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
