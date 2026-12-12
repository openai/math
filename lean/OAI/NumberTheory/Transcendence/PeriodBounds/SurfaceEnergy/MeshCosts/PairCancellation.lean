module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ReflectionLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EdgeMatching
import OAI.NumberTheory.Transcendence.Schanuel.Places.Extension

/-!
# Cancelling pairs

An assignment means real box values on the triangles themselves.
Each *single* equation (from a closed surface) satisfies the
separation inequality, by matching and cancelling opposite
occurrences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

variable {X : Type u} [MetricSpace X]

/-- Possible values for the assignment. -/
def Small (b : (ℂ → X) → ℝ) : Prop :=
  ∀ f, |b f| ≤ mapArea f patch

private theorem nn (f : ℂ → X) : 0 ≤ mapArea f patch :=
  integral_nonneg (fun _ => Real.sqrt_nonneg _)

theorem small_zero : Small (X := X) (fun _ => 0) := fun f => by
  simpa using nn f

variable [WSpace X] [Space X]

namespace Records
variable (d : Records X)

include d

lemma double_zero {a : ℂ → X} {A : ℝ} (h : (Scroll.double a).Owes A) : A = 0 := by
  let k : Bool ≃ Bool := (show Function.Involutive (!·) from Bool.not_not).toPerm
  have e : (Scroll.double a).comp k = (Scroll.double a).rev := rfl
  have hc := d.comp h k
  rw [e] at hc
  linarith [d.unique hc (d.rev h)]

lemma cancel {ι : Type} [Finite ι] {p : Scroll X ι} {a : ℂ → X} {A : ℝ}
    (h : ((Scroll.double a).plus p).Owes A) : p.Owes A := by
  obtain ⟨L,hL⟩ := h.lip
  obtain ⟨B,hB⟩ := d.owed (Scroll.sewn_double a) (L := L) fun i => hL (.inl i)
  obtain ⟨C,hC⟩ := d.owed (Scroll.sewn_of_double_plus h.sewn) (L := L)
    fun i => hL (.inr i)
  rwa [d.unique h (d.plus hB hC), d.double_zero hB, zero_add]

end Records


structure DefectExtension (X : Type u) [MetricSpace X] [WSpace X] [Space X] where
  band : (ℂ → X) → ℝ
  nn : ∀ f, 0 ≤ band f
  area : ∀ f, band f ≤ mapArea f patch
  bound {ι : Type} [Finite ι] {p : Scroll X ι} {a : ℝ} (h : p.Owes a) :
    |a| ≤ ∑' i, band (p.f i)

namespace DefectExtension

variable (T : DefectExtension X)

def slim (b : (ℂ → X) → ℝ) : Prop :=
  ∀ f, |b f| ≤ T.band f

lemma slim_zero : T.slim (fun _ => 0) := fun f => by simpa using T.nn f

theorem single (d : Records X) {ι : Type} [Finite ι] {p : Scroll X ι} {A : ℝ}
    (h : p.Owes A) : ∃ b, T.slim b ∧ A ≤ p.sum b := by
  classical
  suffices step : ∀ n : ℕ, ∀ (ι : Type) (_ : Finite ι), Nat.card ι = n →
      ∀ p : Scroll X ι, p.Owes A → ∃ b, T.slim b ∧ A ≤ p.sum b from
    step _ ι inferInstance rfl p h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ι _ rfl p h
    by_cases hs : ∃ i j, p.neg i = false ∧ p.neg j = true ∧ p.f i = p.f j
    · obtain ⟨i,j,hi,hj,e⟩ := hs
      obtain ⟨κ,hκ,k,q,eq,lt⟩ := Scroll.split hi hj e
      have qh := d.comp h k
      rw [eq] at qh
      obtain ⟨b,hb,hq⟩ := ih _ lt _ hκ rfl q (d.cancel qh)
      refine ⟨b,hb,?_⟩
      rwa [← Scroll.comp_sum p k, eq, Scroll.plus_sum, Scroll.double_sum, zero_add]
    let b f := if ∃ i, p.neg i = true ∧ p.f i = f then
      -T.band f else T.band f
    refine ⟨b, fun f => ?_, (le_trans (le_trans (le_abs_self A) (T.bound h)) ?_)⟩
    · unfold b
      split <;> simp [abs_of_nonneg (T.nn f)]
    · refine le_of_eq (tsum_congr fun i => ?_)
      cases en : p.neg i
      · have e : ¬ ∃ j, p.neg j = true ∧ p.f j = p.f i :=
          fun ⟨j,hj,e⟩ => hs ⟨i,j,en,hj,e.symm⟩
        simp [Scroll.sign, en, b, e]
      · have e : ∃ j, p.neg j = true ∧ p.f j = p.f i := ⟨i,en,rfl⟩
        simp [Scroll.sign, en, b, e]

/-- Tests on possible assignments. -/
private abbrev Test :=
  {b : (ℂ → X) → ℝ // T.slim b} → ℝ

/-- Should have nonnegative mean, as witnessed by at most one equation. -/
private inductive Passes : T.Test → Prop
  | nn {t : T.Test} (h : ∀ b, 0 ≤ t b) : Passes t
  | one {t : T.Test} {ι : Type} [Finite ι] {p : Scroll X ι} {d : ℝ}
      (h : p.Owes d) (ht : ∀ b, p.sum b.val - d ≤ t b) : Passes t

variable (R : Records X)
include R

private theorem pass_add {t u : T.Test} (ht : T.Passes t) (hu : T.Passes u) :
    T.Passes (t+u) := by
  rcases ht with ⟨h⟩ | ⟨h,ht⟩ <;> rcases hu with ⟨h'⟩ | ⟨h',hu⟩
  · exact .nn fun b => add_nonneg (h b) (h' b)
  · exact .one h' fun b => (hu b).trans (le_add_of_nonneg_left (h b))
  · exact .one h fun b => (ht b).trans (le_add_of_nonneg_right (h' b))
  · refine .one (R.plus h h') fun b => ?_
    rw [Scroll.plus_sum, add_sub_add_comm]
    exact add_le_add (ht b) (hu b)

private theorem consistent : ¬ T.Passes (fun _ => -1) := by
  have no : ¬ (0 : ℝ) ≤ -1 := by norm_num
  intro h
  rcases h with ⟨h⟩ | ⟨h,h'⟩
  · exact no (h ⟨_,T.slim_zero⟩)
  · obtain ⟨b,hb,e⟩ := T.single R h
    exact no ((sub_nonneg.mpr e).trans (h' ⟨b,hb⟩))

open OAI.NumberTheory.Transcendence.Schanuel.Places in
theorem exists_letter : ∃ b : (ℂ → X) → ℝ, Letter b ∧ T.slim b := by
  let P : Place := .arch AlgEquiv.refl
  have hP : P.a = 1 := rfl
  let light (t : T.Test) := LogBoundedOn (fun _ => P) t
  let c (r : ℝ) : T.Test := fun _ => r
  obtain ⟨M,hM,h⟩ := Places.extension (fun _ => P) T.Passes (fun h => .nn h)
    (fun ha hb => T.pass_add R ha hb) (fun x => ⟨|P.log x|, .nn fun _ => by simp [hP]⟩)
    (T.consistent R)
  have cM (r : ℝ) : M (c r) = r := by
    rw [show c r = r • (fun _ => P.a) from funext fun _ => (mul_one r).symm]
    rw [map_smul, hM, smul_eq_mul, mul_one]
  have cL (r : ℝ) : light (c r) := by
    have : light (fun _ => r * P.a) := LogBoundedOn.a.const_mul r
    simpa [c,hP] using this
  let t (f : ℂ → X) : T.Test := fun b => b.val f
  have tL (f) : light (t f) :=
    LogBoundedOn.mono_abs (cL (T.band f)) fun b => b.property f
  let b₀ f := M (t f)
  have pays {ι : Type} [Finite ι] {p : Scroll X ι} {d : ℝ} (hp : p.Owes d) :
      d ≤ p.sum b₀ := by
    let := Fintype.ofFinite ι
    let u := ∑ i, p.sign i • t (p.f i)
    have uL : light u := by
      rw [show u = (fun b => ∑ i, p.sign i * t (p.f i) b) by
        ext; simp [u]]
      exact LogBoundedOn.sum _ fun i _ => LogBoundedOn.const_mul _ (tL _)
    have pass : T.Passes (u - c d) := by
      refine .one hp fun b => ?_
      simp [Scroll.sum, tsum_fintype, u, t, c]
    have := h (f := u - c d) (LogBoundedOn.sub uL (cL d)) pass
    rw [map_sub, cM, sub_nonneg] at this
    simpa [u, Scroll.sum, tsum_fintype, b₀] using this
  have mono (x y : T.Test) (hx : light x) (hy : light y) (hxy : x ≤ y) :
      M x ≤ M y := by
    rw [← sub_nonneg, ← map_sub]
    exact h (LogBoundedOn.sub hy hx) (.nn fun b => sub_nonneg.mpr (hxy b))
  have slim : T.slim b₀ := by
    intro f
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact (cM _).symm.trans_le
        (mono _ _ (cL _) (tL _) fun b => (abs_le.mp (b.property f)).1)
    · exact (mono _ _ (tL _) (cL _) fun b => (abs_le.mp (b.property f)).2).trans_eq (cM _)
  refine ⟨b₀, ⟨?_, ?_⟩, slim⟩
  · intro f _ _
    exact (slim f).trans (T.area f)
  · intro ι _ S _ _ _ N g p hp F f L hf hF
    let s : Scroll X ι := ⟨N.neg, f⟩
    have owes : s.Owes _ := .mk hp rfl F hf hF
    have := pays (R.rev owes)
    rw [Scroll.rev_sum, neg_le_neg_iff] at this
    exact this.antisymm (pays owes)

end DefectExtension

/-! ## Ordinary weights -/

namespace Records
variable (d : Records X)

def patchTariff : DefectExtension X :=
  ⟨fun f => mapArea f patch, fun f => by simpa using small_zero f,
    fun _ => le_rfl, fun h => d.bound h⟩

include d

/-- Meet one equation as an inequality. -/
theorem single {ι : Type} [Finite ι] {p : Scroll X ι} {A : ℝ}
    (h : p.Owes A) : ∃ b, Small b ∧ A ≤ p.sum b :=
  d.patchTariff.single d h

end Records

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
