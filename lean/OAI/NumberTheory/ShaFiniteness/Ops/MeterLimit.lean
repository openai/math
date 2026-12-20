module

public import OAI.NumberTheory.ShaFiniteness.Ops.CutMatchApprox
public import OAI.NumberTheory.ShaFiniteness.Flags.Action

/-!
# Passing a meter through a cut match

As long as all levels of the dials lift, lattice and gate compatibility
suffices. Each dial has the same law across all indices, so its lifted
cuts already have the lengths prescribed by that law; these assemble a
flag directly, and give uniform approximation by matching rounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.CutMatch
open OAI.NumberTheory.HeckeWeil.AR Filter Topology Set MeasureTheory

variable {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → Type*} {Y : Type*}
  [∀ i, Flags (X i)] [Flags Y] (M : CutMatch l X Y)

lemma le {A a B b} (h : M.Rel A a) (k : M.Rel B b) (u : ∀ i, A i ≤ B i) : a ≤ b :=
  inf_eq_left.mp (eq_of_len_eq inf_le_left <|
    tendsto_nhds_unique ((M.trace (M.inf h k)).congr
      (fun i => congrArg len (inf_eq_left.mpr (u i)))) (M.trace h))

lemma eq {A a B b} (h : M.Rel A a) (k : M.Rel B b) (u : ∀ i, A i = B i) : a = b :=
  le_antisymm (M.le h k (fun i => (u i).le)) (M.le k h (fun i => (u i).ge))

lemma exists_common_law (x : ∀ i, X i) (r : ∀ i, rate (X i) = rate Y)
    (μ : Measure ℝ) (k : ∀ i, displ 0 (x i) = μ)
    (h : ∀ t, ∃ a, M.Rel (fun i => cut (x i) t) a) :
    ∃ y, M.Lim x y ∧ (∀ t, M.Rel (fun i => cut (x i) t) (cut y t)) ∧ displ 0 y = μ := by
  choose A hA using h
  have anti : Antitone A :=
    fun _ _ h => M.le (hA _) (hA _) fun _ => antitone_cut _ h
  let ⟨i⟩ := Filter.nonempty_of_neBot l
  have tr (t : ℝ) : len (A t) = len (cut (x i) t) :=
    tendsto_nhds_unique (M.trace (hA t)) (tendsto_const_nhds.congr fun j => by
      rw [← tail_displ, ← tail_displ, k, k])
  have fil : IsFil A := by
    refine ⟨anti, fun t => ?_, ?_⟩
    · refine tendsto_iff_dist_tendsto_zero.mpr
        ((tendsto_iff_dist_tendsto_zero.mp (cut_left (x i) t)).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [dist_comm, dist_comm (A s), dist_rank_of_le (antitone_cut _ hs),
        dist_rank_of_le (anti hs), tr, tr]
    · have e : tailLen A = tailLen (cut (x i)) :=
        funext fun _ => by simp only [tailLen, tr, total_obj, r]
      rw [e]
      exact (isFil_cut _).tail
  obtain ⟨y, rfl⟩ := exists_cut (X := Y) A fil
  have law : displ 0 y = μ := by
    rw [← k i]
    apply Measure.ext_of_Ici
    intro t
    have e := congrArg ENNReal.ofReal
      (((tail_displ y t).trans (tr t)).trans (tail_displ _ _).symm)
    rwa [ofReal_measureReal, ofReal_measureReal] at e
  exact ⟨y, M.lim_of_common_law hA (fun j => (k j).trans law.symm), hA, law⟩

lemma exists_meter (m : ∀ i, Meter (X i)) (ρ : GateAction (Obj Y))
    (r : ∀ i, rate (X i) = rate Y)
    (motion : ∀ g {A a}, M.Rel A a → M.Rel (fun i => (m i).action g (A i)) (ρ g a))
    (levels : ∀ v t, ∃ a, M.Rel (fun i => cut ((m i).dial v) t) a) :
    ∃ b : Meter Y, b.action = ρ ∧ ∀ v t, M.Rel (fun i => cut ((m i).dial v) t) (cut (b.dial v) t) := by
  choose y lim cuts law using fun v =>
    M.exists_common_law (fun i => (m i).dial v) r _
      (fun i => ((m i).dial_law v).trans (by rw [r])) (levels v)
  have gate (g : Gate) (v w : Vec)
      (h : ∀ i, (m i).act g ((m i).dial v) = (m i).dial w) :
      gateAct ρ g (y v) = y w := by
    apply cut_ext
    intro t
    rw [cut_gateAct]
    exact M.eq (motion g (cuts v t)) (cuts w t)
      fun i => (cut_gateAct ..).symm.trans (congrArg (fun x => cut x t) (h i))
  refine ⟨{
    action := ρ
    dial := y
    dial_zero := ?_
    dial_dist_sq := ?_
    dial_law := law
    pos S T g h := gate g _ _ fun i => (m i).pos S T g h
    neg S T g h := gate g _ _ fun i => (m i).neg S T g h
  }, rfl, cuts⟩
  · exact cut_ext fun t => M.eq (cuts 0 t) (M.step_zero.match_cut t)
      fun i => by rw [(m i).dial_zero]
  · intro v w
    exact tendsto_nhds_unique (((lim v).tendsto_dist (lim w)).pow 2)
      (tendsto_const_nhds.congr fun i => by rw [(m i).dial_dist_sq, r])

end OAI.NumberTheory.ShaFiniteness.CutMatch
