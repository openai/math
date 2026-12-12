module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Hull
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.CallsAverage

/-!
# Completion lemmas for arrays
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch ShiftedLattice Filter Topology

variable {ι : Type} {U : Ultrafilter ι} {J : Reg ι}
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {R : (Index J → X) → Y → Prop}
variable {f g : Index J → X} {a b : Y}

lemma Hull.of (h : R f a) : Hull R f a :=
  fun _ hε => ⟨_, _, h, fun _ => (dist_self _).trans_le hε.le, (dist_self _).trans_le hε.le⟩

variable [Lattice X] [Book X] [Lattice Y] [Book Y]

/-- Raw transfer properties (`Tabulates` etc.). -/
structure Packed (U : Ultrafilter ι)
    (R : (Index J → X) → Y → Prop) : Prop where
  volume {f : _} {a : _} (h : R f a) : Mean U J (fun j => vol (f j)) (vol a)
  calls {f g : _} {a b : _} (hf : R f a) (hg : R g b) (t : ℝ) :
    Mean U J (fun j => call (f j) (g j) t) (call a b t)
  metric {f g : _} {a b : _} (hf : R f a) (hg : R g b) {r : ℝ}
    (hr : ∀ j, dist (f j) (g j) ≤ r) : dist a b ≤ r

namespace Packed
variable (h : Packed U R)
include h

lemma dist_le (ha : Hull R f a) (hb : Hull R g b) {r : ℝ}
    (hr : ∀ j, dist (f j) (g j) ≤ r) :
    dist a b ≤ r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨f',a',ha',dfa,da⟩ := ha (ε/4) (by positivity)
  obtain ⟨g',b',hb',dfb,db⟩ := hb (ε/4) (by positivity)
  rw [dist_comm] at db
  have h' : dist a' b' ≤ r + ε/2 := h.metric ha' hb' fun j => by
    linarith only [dfa j, dfb j, hr j, dist_triangle4 (f' j) (f j) (g j) (g' j),
      dist_comm (f j) (f' j)]
  linarith only [h', da, db, dist_triangle4 a a' b' b]

lemma unique (ha : Hull R f a) (hb : Hull R f b) : a = b :=
  dist_le_zero.mp (h.dist_le ha hb fun _ => (dist_self _).le)

lemma exists_of_approx [CompleteSpace Y]
    (happrox : ∀ ε > (0:ℝ), ∃ g b, R g b ∧ ∀ j, dist (f j) (g j) ≤ ε) :
    ∃ a, Hull R f a := by
  obtain ⟨δ, mono, pos, lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose g b hR hd using fun n => happrox (δ n) (pos n)
  have hb : CauchySeq b := by
    refine cauchySeq_of_le_tendsto_0' (fun n => δ n + δ n) ?_ (by simpa using lim.add lim)
    intro n m hnm
    exact h.metric (hR n) (hR m) fun j => (dist_triangle _ (f j) _).trans
      (add_le_add ((dist_comm ..).trans_le (hd n j))
        ((hd m j).trans (mono.antitone hnm)))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hb
  refine ⟨a, fun ε hε => ?_⟩
  obtain ⟨n, hn, kn⟩ := ((lim.eventually (gt_mem_nhds hε)).and
    ((Metric.tendsto_nhds.mp ha) ε hε)).exists
  exact ⟨_, _, hR n, fun j => (hd n j).trans hn.le, (dist_comm ..).trans_le kn.le⟩

variable [Priced X] [Priced Y]

omit h in
private lemma settle {u : Index J → ℝ} {x y : ℝ} (hu : Mean U J u x)
    (k : ∀ ε > (0:ℝ), ∃ v z, Mean U J v z ∧ (∀ j, dist (u j) (v j) ≤ ε) ∧ dist y z ≤ ε) :
    x = y := by
  apply dist_le_zero.mp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨v,z,vm,hv,hz⟩ := k (ε/2) (by positivity)
  have xz : dist x z ≤ ε/2 := by
    simp_rw [Real.dist_eq, abs_sub_le_iff] at hv ⊢
    exact ⟨(hu.sub vm).le (.const _) (fun j => (hv j).1),
      (vm.sub hu).le (.const _) (fun j => (hv j).2)⟩
  linarith only [dist_triangle_right x y z, xz, hz]

lemma eq_vol (ha : Hull R f a) {x : ℝ} (hu : Mean U J (fun j => vol (f j)) x) :
    x = vol a := by
  refine settle hu fun ε hε => ?_
  obtain ⟨f',a',ha',dfa,da⟩ := ha ε hε
  refine ⟨_, _, h.volume ha', fun j => ?_, ?_⟩
  · exact (Real.dist_eq ..).trans_le ((abs_vol_sub_vol ..).trans (dfa j))
  · exact (Real.dist_eq ..).trans_le ((abs_vol_sub_vol ..).trans da)

lemma eq_call (ha : Hull R f a) (hb : Hull R g b) {t x : ℝ}
    (hu : Mean U J (fun j => call (f j) (g j) t) x) :
    x = call a b t := by
  refine settle hu fun ε hε => ?_
  obtain ⟨f',a',ha',dfa,da⟩ := ha (ε/2) (by positivity)
  obtain ⟨g',b',hb',dfb,db⟩ := hb (ε/2) (by positivity)
  refine ⟨_, _, h.calls ha' hb' t, fun j => ?_, ?_⟩
  · exact (dist_call_le ..).trans (by rw [dist_self]; linarith only [dfa j, dfb j])
  · exact (dist_call_le ..).trans (by rw [dist_self]; linarith only [da, db])

lemma le (ha : Hull R f a) (hb : Hull R g b) (k : ∀ j, f j ≤ g j) :
    a ≤ b := by
  rw [← gap_eq_zero, ← call_zero, eq_comm]
  refine h.eq_call hb ha ?_
  simpa only [call_zero, fun j => gap_eq_zero.mpr (k j)] using
    (Mean.const (U := U) (J := J) 0)

variable {K : Type*} [MetricSpace K] [CompactSpace K]
variable {z : ∀ i, J i → K} {F G : K → X}

lemma pick_vol (hc : Continuous F) (ha : Hull R (pick U J z F) a) :
    Tendsto (fun i => (∑ j, vol (F (z i j))) / J.dim i) U (𝓝 (vol a)) :=
  realize_mean z (lipschitz_vol.continuous.comp hc) fun _ => h.eq_vol ha

lemma pick_call (hc : Continuous F) (hc' : Continuous G)
    (ha : Hull R (pick U J z F) a) (hb : Hull R (pick U J z G) b) (t : ℝ) :
    Tendsto (fun i => (∑ j, call (F (z i j)) (G (z i j)) t) / J.dim i)
      U (𝓝 (call a b t)) :=
  realize_mean z (continuous_call_comp hc hc' continuous_const)
    fun _ => h.eq_call ha hb

lemma pick_dist (hc : Continuous F) (hc' : Continuous G)
    (ha : Hull R (pick U J z F) a) (hb : Hull R (pick U J z G) b) :
    Tendsto (fun i => (∑ j, dist (F (z i j)) (G (z i j)) ^ 2) / J.dim i)
      U (𝓝 (dist a b ^ 2)) := by
  refine dist_average U J z hc hc' fun t => ?_
  simpa only [Finset.sum_add_distrib, add_div] using
    (h.pick_call hc hc' ha hb t).add (h.pick_call hc' hc hb ha t)

omit [Priced X] [Priced Y] in
lemma pick_exists [CompleteSpace Y]
    (approx : ∀ (n : ℕ) (v : Fin n → X) (tag : ∀ i, J i → Fin n),
      ∀ ε > (0:ℝ), ∃ g b, R g b ∧ ∀ j, dist (pick U J tag v j) (g j) ≤ ε)
    (z : ∀ i, J i → K) (hc : Continuous F) :
    ∃ a, Hull R (pick U J z F) a := by
  refine h.exists_of_approx fun ε hε => ?_
  have pos : 0 < ε/2 := by positivity
  obtain ⟨t,-,fin,hit⟩ := (isCompact_range hc).finite_cover_balls pos
  let := fin.fintype
  let e := (Fintype.equivFin t).symm
  let v := fun s => (e s).val
  have find i j : ∃ s, dist (F (z i j)) (v s) < ε/2 := by
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hit (Set.mem_range_self (z i j)))
    obtain ⟨hxt,hball⟩ := Set.mem_iUnion.mp hx
    exact ⟨e.symm ⟨x,hxt⟩, by unfold v; rw [e.apply_symm_apply]; exact hball⟩
  choose tag ht using find
  obtain ⟨g,b,hb,hg⟩ := approx _ v tag _ pos
  refine ⟨_, _, hb, fun j => ?_⟩
  have he : dist (pick U J z F j) (pick U J tag v j) ≤ ε/2 := by
    have h₁ : Tendsto (fun i => F (z i (j i))) U (𝓝 (pick U J z F j)) :=
      (hc.tendsto _).comp (U.map _).le_nhds_lim
    have h₂ : Tendsto (fun i => v (tag i (j i))) U (𝓝 (pick U J tag v j)) :=
      ((continuous_of_discreteTopology (f := v)).tendsto _).comp (U.map _).le_nhds_lim
    exact le_of_tendsto' (h₁.dist h₂) fun i => (ht i (j i)).le
  exact (dist_triangle ..).trans ((add_le_add he (hg j)).trans (by linarith only))

end Packed

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
