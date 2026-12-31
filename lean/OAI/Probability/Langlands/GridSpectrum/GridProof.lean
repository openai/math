module

public import OAI.Probability.Langlands.GridSpectrum.Snapshot

/-!
# Grid spectrum

Assembly of the measurable readouts. Proves `API`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace OAI.Probability.Langlands.GridSpectrum

open scoped RealInnerProductSpace
open InnerProductSpace

open scoped Analysis.Langlands.RealOrth Rep

attribute [local instance] ball_nonempty

def Test.rowBlock (a : Test) (i : ℕ) : ℕ ↪ ℕ :=
  ⟨fun n ↦ a.row (.inl (i,n)), fun _ _ h ↦ by simpa using a.row.injective h⟩

def Test.colBlock (a : Test) (i : ℕ) : ℕ ↪ ℕ :=
  ⟨fun n ↦ a.col (i,n), fun _ _ h ↦ by simpa using a.col.injective h⟩

namespace Snapshot
variable {r : Rep} (t : Snapshot r)

def U (a : Test) (i : ℕ) (s : Ω) := t.frame (fun n ↦ X (a.rowBlock i n) s)
def V (a : Test) (b : Bool) (s : Ω) := t.coord (X (a.row (.inr b)) s)

lemma cross :
    ∃ O : Cross → Orth t.n, Measurable O ∧ ∀ (a : Test) i j,
      ∀ᵐ s ∂r.P, O (a.cross i j (bitsOf r.b s)) = t.U a i s * (t.U a j s)⁻¹ := by
  let k := @Prod.mk Bool ℕ
  obtain ⟨o,mo,ho⟩ := t.readout k
    (fun x ↦ t.frame (x ∘ k false) * (t.frame (x ∘ k true))⁻¹)
    (by fun_prop)
    (fun x y g _ h ↦ by
      rw [← h,← h,mul_inv_rev, mul_assoc, mul_inv_cancel_left])
  refine ⟨fun z ↦ o (fun x n ↦ z x (false,n)),by fun_prop,fun a i j ↦ ?_⟩
  exact ho (fun x ↦ a.rowBlock (cond x.1 j i) x.2) (a.colBlock i)
    (fun b ↦ (a.rowBlock (cond b j i)).injective)

lemma cocycle {O : Cross → Orth t.n} (mo : Measurable O) (ho : ∀ (a : Test) i j,
    ∀ᵐ s ∂r.P, O (a.cross i j (bitsOf r.b s)) = t.U a i s * (t.U a j s)⁻¹)
    (a : Test) :
    ∀ᵐ z ∂r.law, O (a.cross 0 1 z) * O (a.cross 1 2 z) = O (a.cross 0 2 z) := by
  rw [Rep.law, ae_map_iff (measurable_bitsOf r.mb).aemeasurable
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  filter_upwards [ho a 0 1, ho a 1 2, ho a 0 2] with s h₁ h₂ h₃
  rw [h₁,h₂,h₃,mul_assoc,inv_mul_cancel_left]

lemma within (k : ℕ) :
    ∃ v : Square Bool → Ball t.n, Measurable v ∧ ∀ (a : Test) i,
      ∀ᵐ s ∂r.P, v (reindex (a.rowBlock i) (a.colBlock i) (bitsOf r.b s)) =
        t.U a i s • t.coord (X (a.rowBlock i k) s) := by
  obtain ⟨v,mv,hv⟩ := t.readout (fun _ : Unit ↦ id)
    (fun x ↦ t.frame (x ∘ id) • t.coord (x k))
    (by fun_prop)
    (fun x y g e h ↦ by rw [← h (),mul_smul,e])
  exact ⟨v,mv,fun a i ↦ hv (a.rowBlock i) (a.colBlock i) (fun _ ↦ (a.rowBlock i).injective)⟩

lemma extra :
    ∃ v : Extra → Ball t.n, Measurable v ∧ ∀ (a : Test) i b,
      ∀ᵐ s ∂r.P, v (a.extra i b (bitsOf r.b s)) = t.U a i s • t.V a b s := by
  obtain ⟨v,mv,hv⟩ := t.readout (fun _ : Unit ↦ some)
    (fun x ↦ t.frame (x ∘ some) • t.coord (x none))
    (by fun_prop)
    (fun x y g e h ↦ by rw [← h (),mul_smul,e])
  exact ⟨v,mv,fun a i b ↦ hv
    (fun x ↦ a.row (x.elim (.inr b) (fun k ↦ .inl (i,k)))) (a.colBlock i)
    (fun _ ↦ (a.rowBlock i).injective)⟩

lemma data (hvary : t.Varies) : Nonempty (Data r.law) := by
  obtain ⟨O,mo,ho⟩ := t.cross
  obtain ⟨v,mv,hv⟩ := t.extra
  have m := (measurable_bitsOf r.mb).aemeasurable (μ := r.P)
  refine ⟨⟨t.n,O,v,mo,mv,t.cocycle mo ho,?_,?_⟩⟩
  · intro a
    rw [Rep.law, ae_map_iff m (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    filter_upwards [ho a 0 1, hv a 0 false, hv a 1 false] with s h₁ h₂ h₃
    rw [h₁,h₂,h₃,mul_smul,inv_smul_smul]
  · intro a
    rw [pos_iff_ne_zero]
    change ¬ ∀ᵐ z ∂r.law, v (a.extra 0 false z) = v (a.extra 0 true z)
    intro h
    rw [Rep.law, ae_map_iff m (measurableSet_eq_fun (by fun_prop) (by fun_prop))] at h
    have ne : a.row (.inr false) ≠ a.row (.inr true) := a.row.injective.ne (by simp)
    apply hvary ne
    filter_upwards [hv a 0 false, hv a 0 true, h] with s h₁ h₂ e
    rw [h₁,h₂] at e
    exact MulAction.injective _ e

end Snapshot

theorem proved : API where
  get μ _ t he hd hs hv := by
    obtain ⟨r,e⟩ := representation he hd hs t
    have h : 0 < r.law {b | b 0 0 ≠ b 1 0} := by
      change 0 < r.law {b | b 0 0 = b 1 0}ᶜ
      rw [e, Measure.map_apply (measurable_threshold t)
        (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl]
      exact hv
    obtain ⟨s,hvar⟩ := r.snapshot h
    rw [← e]
    exact s.data hvar

end OAI.Probability.Langlands.GridSpectrum
