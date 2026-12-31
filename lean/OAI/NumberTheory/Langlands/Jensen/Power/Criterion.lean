module

public import OAI.NumberTheory.Langlands.Jensen.Power.Deck.PowerCurve
public import OAI.NumberTheory.Langlands.Jensen.Curve
import OAI.NumberTheory.Langlands.Jensen.BoxTests
import OAI.NumberTheory.Langlands.TestsBasic
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Primitive criterion under local word estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Jensen.Power

open Rack BLine Set Filter Topology

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
  {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {g : Gens S K} {i : Side}

def Deck.Finite (D : Deck S K) : Prop :=
  {p : (Σ A, K → S A) | p.2 ∈ D.letters p.1}.Finite ∧ D.tones.Finite

variable {U : Set (BLine K)} {x : K → S A}

private lemma expand (hx : Expr S (HarmOn U) g x) (i : Side)
    {f} (hf : HarmOn U f) (y : S A) :
    ∃ D : Deck S K, D.Finite ∧ D.letters ≤ g ∧ (∀ {h}, h ∈ D.tones → HarmOn U h) ∧
      ∃ k, D.Expands i (fun z => shift (i.bound (x z) y) (f z)) k 2 := by
  let d (p : Finset (Σ A, K → S A) × Finset (K → ℝ)) : Deck S K := {
    letters := fun A => {a | ⟨A, a⟩ ∈ p.1 ∧ a ∈ g A}
    tones := {h | h ∈ p.2 ∧ HarmOn U h}
  }
  classical
  have hl {A} {a} (ha : a ∈ g A) : ∀ᶠ p in atTop, a ∈ (d p).letters A :=
    eventually_atTop.2 ⟨({⟨A, a⟩}, ∅), fun _ hp => ⟨hp.1 (Finset.mem_singleton_self _), ha⟩⟩
  have ht {h} (hh : HarmOn U h) : ∀ᶠ p in atTop, h ∈ (d p).tones :=
    eventually_atTop.2 ⟨(∅, {h}), fun _ hp => ⟨hp.2 (Finset.mem_singleton_self _), hh⟩⟩
  obtain ⟨p,hf,k,hk⟩ := ((ht hf).and (Deck.eventually_expands (i := i) hx hl ht)).exists
  refine ⟨d p, ⟨p.1.finite_toSet.subset (fun _ ha => ha.1),
      p.2.finite_toSet.subset (fun _ hh => hh.1)⟩, fun _ _ ha => ha.2, fun hh => hh.2, k+1, ?_⟩
  rw [← one_add_one_eq_two]
  exact (hk.bound (.const y)).tone hf

def Estimates (U : Set (BLine K)) (g : Gens S K) (i : Side) : Prop :=
  ∀ (b : Box K), b.set ⊆ U → ∀ D : Deck S K, D.Finite → D.letters ≤ g →
    (∀ {h}, h ∈ D.tones → HarmOn b.set h) → D.Control b.set i

private lemma tests {g' : Gens S K} (h : SampleTestOn S U g i) (hs : g' ≤ g) :
    SampleTestOn S U g' i := by
  suffices imp : ∀ {A} {x : K → S A}, Jensen.Word S g' x → Jensen.Word S g x from
    fun _ _ hx => h (imp hx)
  intro _ _ hx

  induction hx with
  | var h => exact .var (hs _ h)
  | mul _ _ ih ik => exact .mul ih ik

variable [IsAlgClosed K] [CompleteSpace K]

lemma Estimates.call (he : Estimates U g i)
    (hc : S.Convolution) (hU : IsOpen U)
    (hr : ∀ {A} {x}, x ∈ g A → RegOn U x)
    (hs : SampleTestOn S U g i)
    {p} (hp : p ∈ U) (hx : Expr S (HarmAt p) g x) (y : S A) :
    WPSHAt p (fun z => i.gap (x z) y) := by
  obtain ⟨V,hV,hx⟩ := hx.exists_nhds
  let W := interior (U ∩ V)
  have hw : W ∈ 𝓝 p := interior_mem_nhds.mpr (inter_mem (hU.mem_nhds hp) hV)
  have hwu : W ⊆ U := interior_subset.trans inter_subset_left
  have hx : Expr S (HarmOn W) g x :=
    hx.of_shift_imp (fun h => h.mono (interior_subset.trans inter_subset_right))
  have reg := hx.regOn (fun h => (hr h).mono hwu)
  have rg : RegOn W (fun z => i.gap (x z) y) := by
    cases i
    · exact reg.gap (.const y)
    · exact (RegOn.const y).gap reg
  refine ⟨W, hw, ⟨?_, fun z hz => (rg.cont z hz).upperSemicontinuousAt, ?_⟩⟩
  · intro q hq
    simpa [Real.dist_eq] using rg.bounded q hq
  intro b hb h hh hbd z hz

  obtain ⟨B,hb',hB⟩ := b.exists_larger (U := W ∩ {q | HarmAt q h})
    (fun q hq => inter_mem (isOpen_interior.mem_nhds (hb hq)) (hh q hq).eventually)
  have hw' := hB.trans inter_subset_left
  let f z := -i.orient (h z + value i y)
  have hh' : HarmOn B.set h := fun _ hq => (hB hq).2
  have hf : HarmOn B.set f := by
    cases i
    · exact (hh'.add (harmOn_const _)).neg
    · exact (hh'.add (harmOn_const _)).neg.neg
  obtain ⟨D,hfin,hg,ht,k,hex⟩ := expand (hx.of_shift_imp (fun h => h.mono hw')) i hf y
  have ready : D.Ready B.set i :=
    ⟨he B (hw'.trans hwu) D hfin hg ht, ht, tests (hs.mono (hw'.trans hwu)) hg⟩
  have key v : value i (shift (i.bound (x v) y) (f v)) ≤ 0 ↔ i.gap (x v) y ≤ h v := by
    have hi : i.orient (f v) = -(h v + value i y) := by cases i <;> simp [f]
    rw [value_shift, hi, ← sub_eq_add_neg, gap_value, sub_nonpos, sub_le_iff_le_add]
  exact (key z).mp (hex.center hc ready hb' hz
    (fun q hq => (hbd q hq).mono fun v hv => (key v).mpr hv))

lemma Estimates.on (he : Estimates U g i)
    (hc : S.Convolution) (hU : IsOpen U)
    (hr : ∀ {A} {x}, x ∈ g A → RegOn U x)
    (hv : ∀ {A} {x}, x ∈ g A → HarmOn U (fun z => rk (x z)))
    (hs : SampleTestOn S U g i) :
    On S U g where
  reg := hr
  rank := hv
  test hp _ _ hx y := by
    have h := he.call hc hU hr hs hp hx y
    cases i
    · exact h
    · have eq z : gap z y = Side.neg.gap z y + (rk z - rk y) := by
        simp only [Side.neg_gap, gap, inf_comm]
        ring
      simp_rw [eq]
      exact h.add ((hx.harmAt (fun h => hv h _ hp)).sub (harmAt_const _)).wpshAt

end OAI.NumberTheory.Langlands.Jensen.Power
