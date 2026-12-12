module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.TriangleAssignments
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle

/-!
# Defect on signed families

Preparations to triangle assignment existence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

/-- A signed family of triangles. -/
structure Scroll (X : Type u) (ι : Type) where
  neg : ι → Bool
  f : ι → ℂ → X

namespace Scroll

variable {X : Type u} {ι κ : Type}

def sign (p : Scroll X ι) (i : ι) : ℝ := if p.neg i then -1 else 1

def sum (p : Scroll X ι) (b : (ℂ → X) → ℝ) : ℝ :=
  ∑' i, p.sign i * b (p.f i)

def rev (p : Scroll X ι) : Scroll X ι :=
  ⟨fun i => !p.neg i, p.f⟩

def plus (p : Scroll X ι) (q : Scroll X κ) : Scroll X (ι ⊕ κ) :=
  ⟨Sum.elim p.neg q.neg, Sum.elim p.f q.f⟩

def comp (p : Scroll X ι) (k : κ → ι) : Scroll X κ :=
  ⟨p.neg ∘ k, p.f ∘ k⟩

def double (a : ℂ → X) : Scroll X Bool := ⟨id, fun _ => a⟩

lemma rev_sum (p : Scroll X ι) (b) : p.rev.sum b = -p.sum b := by
  unfold sum
  rw [← tsum_neg]
  refine tsum_congr fun i => ?_
  cases h : p.neg i <;> simp [sign, rev, h]

lemma plus_sum [Finite ι] [Finite κ] (p : Scroll X ι) (q : Scroll X κ) (b) :
    (p.plus q).sum b = p.sum b + q.sum b := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  unfold sum
  rw [tsum_fintype, tsum_fintype, tsum_fintype, Fintype.sum_sum_type]
  rfl

lemma comp_sum (p : Scroll X ι) (k : κ ≃ ι) (b) : (p.comp k).sum b = p.sum b :=
  k.tsum_eq (fun i => p.sign i * b (p.f i))

lemma double_sum (a : ℂ → X) (b) : (double a).sum b = 0 := by
  simp [sum, tsum_fintype, sign, double]

lemma ext {p q : Scroll X ι} (h : ∀ i, p.neg i = q.neg i)
    (h' : ∀ i, p.f i = q.f i) : p = q := by
  cases p; cases q
  cases funext h
  cases funext h'
  rfl

lemma split {p : Scroll X ι} [Finite ι] {i j : ι} (hi : p.neg i = false)
    (hj : p.neg j = true) (e : p.f i = p.f j) :
    ∃ (κ : Type) (_ : Finite κ) (k : Bool ⊕ κ ≃ ι) (q : Scroll X κ),
      p.comp k = (double (p.f i)).plus q ∧ Nat.card κ < Nat.card ι := by
  classical
  let d (b : Bool) := if b then j else i
  have hd (b) : p.neg (d b) = b := by cases b <;> assumption
  let κ := ↥((range d)ᶜ)
  let k : Bool ⊕ κ ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective d
      (Function.LeftInverse.injective hd)) (Equiv.refl κ)).trans
      (Equiv.Set.sumCompl (range d))
  refine ⟨κ, inferInstance, k, p.comp (Subtype.val : κ → ι), ext ?_ ?_, ?_⟩
  · rintro (b | _)
    · exact hd b
    · rfl
  · rintro ((_ | _) | _)
    · rfl
    · exact e.symm
    · rfl
  · rw [← Nat.card_congr k, Nat.card_sum]
    exact Nat.lt_add_of_pos_left Nat.card_pos

def Sewn (p : Scroll X ι) : Prop :=
  ∃ M : Mesh ι, M.neg = p.neg ∧ M.Closed ∧ M.Fits p.f

lemma Sewn.rev {p : Scroll X ι} (h : p.Sewn) : p.rev.Sewn := by
  obtain ⟨M,e,mc,h⟩ := h
  exact ⟨M.rev, congrArg (fun k i => !k i) e, mc.rev, h.rev⟩

variable [MetricSpace X] [WSpace X] [Space X]

/-- The family can actually be completed to a closed surface and
the resulting defect (signed contribution) is d. -/
inductive Owes (p : Scroll X ι) : ℝ → Prop
  | mk
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {M : Mesh ι} {g : Cloth ι} {r : ι → ℂ → S} (hr : M.Realizes g r)
      (en : M.neg = p.neg)
      (F : S → X) {L : ℝ≥0} (hf : FaceLip L p.f)
      (hF : ∀ i, EqOn (F ∘ r i) (p.f i) patch) :
      Owes p ((SurfaceEnergy.cost F).toReal - MeshGluing.charge g p.f)

variable {p : Scroll X ι} {d : ℝ}

lemma Owes.lip (h : p.Owes d) : ∃ L, FaceLip L p.f := by
  obtain ⟨_,_,_,hf,_⟩ := h
  exact ⟨_, hf⟩

lemma Owes.sewn (h : p.Owes d) : p.Sewn := by
  obtain ⟨hr,en,F,_,hF⟩ := h
  exact ⟨_, en, hr.closed, (hr.fits.comp F).congr hF⟩

end Scroll

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
