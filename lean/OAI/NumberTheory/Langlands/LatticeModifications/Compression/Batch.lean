module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.EN.Batch
import OAI.NumberTheory.Langlands.EN.BatchOps
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MarkBasic

/-!
# Batch propagation in compression

Simultaneous computation across any system at fixed weight, provided
the thermal preparation respects the system.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {I : Type*} {H : I → Geo finiteKit}

/-- The batch respects thermal preparation. -/
structure WarmBatch (P : Batch H) (w : ℝ) : Prop where
  good (i) : Good (H i) w
  warm {ι : Type} [Fintype ι] (b : Box ι) {M : Lab finiteKit}
      (u : Option (Smooth ι M)) {T : ℝ} (hT : 0 ≤ T) :
    P.mark (fun i => b.state (H i) u T)

variable {A N M F : Lab finiteKit}

lemma mark_joint [ActAPI] (P : Batch H) (A N M : Lab finiteKit) (t : ℝ) (ht : 0 ≤ t) :
    P.mark (fun i => (joint (H i) A N M).ray 0 t) := by
  simp_rw [ActAPI.joint_spec _ _ _ _ ht]
  exact P.tens (P.tens (P.anchor ..) (P.anchor ..)) (P.zero _)

lemma mark_extract [ActAPI] (P : Batch H) (T : ℝ) {x : ∀ i, State (H i) (Scene A N M)}
    (h : P.mark x) : P.mark (fun i => extract T (x i)) :=
  (P.split (P.ray (mark_joint P A N M) h _)).2

namespace WarmBatch

variable {P : Batch H} {w : ℝ} (Bch : WarmBatch P w)
  {ι B : Type} [AddCommGroup B] {D : ALab finiteKit} {J : Mark ι B D}
  {T : ℝ} {x : ∀ i, State (H i) D.lab}

variable [FiniteAPI] [Fintype ι] [Finite B]
include Bch

lemma mark_signal {a : Catalyst ι B} {K : ML ι B} (ha : a.Covers K J) (hJ : J.Valid)
    (caps : ∀ i, Caps D (x i) 0 T) (h : P.mark x) :
    P.mark (fun i => a.signal J T (x i)) := by
  obtain ⟨R,L,e,he⟩ := (FiniteAPI.covers hJ ha).chart
  have form (i) : a.signal J T (x i) =
      push e.symm (anchor (H i) R T ⊗ₑ x i ⊗ₑ 0) := by
    rw [← (FiniteAPI.covers hJ ha).signal he (Bch.good i) (caps i)]
    simp
  simp_rw [form]
  exact P.push _ (P.tens (P.anchor ..) (P.tens h (P.zero _)))

variable [Nonempty I] {m : Msg ι B M}

lemma mark_stage (ok : ∀ i, OK w m J T (x i)) (h : P.mark x)
    {s : Stage ι B} (hs : s.Valid m J) :
    P.mark (fun i => s.input m J T (x i)) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact P.push _ (P.tens
    (Bch.mark_signal hs.covers (ok i₀).mark (fun i => (ok i).caps) h)
    (Bch.warm _ _ (ok i₀).nonneg))

lemma mark_trial (ok : ∀ i, OK w m J T (x i)) (h : P.mark x)
    {t : Trial ι B M} {ε} (ht : t.Good m J ε) :
    P.mark (fun i => t.input m J T (x i)) :=
  Bch.mark_stage (m := t.msg m) (fun i => ⟨(ok i).good, ⟨(ok i).msg.pos, (ok i).msg.fair⟩,
    (show (t.mark J).Valid from (ok i).mark.push _ _), (ok i).caps⟩) h ht.valid

open Filter Topology

variable [RealAPI]

lemma near_trial (ok : ∀ i, OK w m J T (x i)) (h : P.mark x)
    {Z : I → Type} [∀ i, MetricSpace (Z i)] [∀ i, CompleteSpace (Z i)]
    [∀ i, Nonempty (Z i)] (r : ∀ i, Readout (H i) M (Z i))
    (probe : ∀ i, IsProbe (H i) T M (r i)) {δ : ℝ} (hd : 0 < δ) :
    ∃ (L Q : Lab finiteKit) (y : ∀ i, State (H i) (Scene L Q M)),
      P.mark y ∧ ∀ i, dist (observe (r i) m J T (x i)) (r i (y i)) ≤ δ := by
  let f := fun ε : ℝ => realC * dimCost ι * ε ^ (1/16 : ℝ) * T * √w
  have cf : Continuous f := by
    unfold f
    exact (((continuous_const.mul
      (continuous_id.rpow_const (fun _ => Or.inr (by norm_num)))).mul
        continuous_const).mul continuous_const)
  have f0 : f 0 = 0 := by norm_num [f]
  have u : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1/2 ∧ f ε ≤ δ :=
    (eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
      ((eventually_le_nhds (by norm_num)).and ((cf.tendsto 0).eventually
        (eventually_le_nhds (f0.trans_lt hd)))))
  obtain ⟨ε,he,h1,hf⟩ := u.exists
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨t,ht,_⟩ := (FiniteAPI.trials (ok i₀).msg (ok i₀).mark).full he
  exact ⟨_, _, _, Bch.mark_trial ok h ht, fun i =>
    ((RealAPI.laws.2 (ok i) (probe i)).trial he.le h1 ht).trans hf⟩

lemma mark_observe (ok : ∀ i, OK w m J T (x i)) (h : P.mark x)
    (r : ∀ i, Readout (H i) M (State (H i) F))
    (probe : ∀ i, IsProbe (H i) T M (r i))
    (nat : ∀ {L Q : Lab finiteKit} {y : ∀ i, State (H i) (Scene L Q M)},
      P.mark y → P.mark (fun i => r i (y i))) :
    P.mark (fun i => observe (r i) m J T (x i)) := by
  refine P.closed fun ε he => ?_
  obtain ⟨L,Q,y,hy,d⟩ := Bch.near_trial ok h r probe he
  exact ⟨_, nat hy, d⟩

lemma mark_compress [ActAPI] [ReadAPI] (ok : ∀ i, OK w m J T (x i)) (h : P.mark x) :
    P.mark (fun i => compress m J T (x i)) :=
  Bch.mark_observe ok h (fun _ => extract T)
    (fun i => ReadAPI.extract_ok (ok i).good (ok i).nonneg _)
    (mark_extract P T)

end WarmBatch

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
