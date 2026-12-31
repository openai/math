module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Rare.SweepRarity
public import OAI.NumberTheory.Langlands.Price.TangentDef

/-!
# Reading at the initial coefficient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe
variable [PricingAPI] {X : Dial}

namespace Flash

def output (L : Flash X) (v : X.C.Obj) : X.C.Obj :=
  L.dress.ob (L.U.ob v)

/-- Attainable as input reading minus defect (relative to LHS reading).
The active actor user's scaling may be inserted into h.right. -/
def Return (X : Dial) (q : Spark) (home : Set X.C.Obj)
    (χ : X.C.Obj → ℂ) (v : X.C.Obj) (w : ℂ) : Prop :=
  ∃ (L : Flash X) (r : ℝ), L.Alight q r home ∧
    χ (L.lamp.ob v) = χ v ∧ χ (L.output v) = w

end Flash

open Flash

/-- Every defect is tiny at a suitable tolerance (even one using tiny
masks), for a fixed object. -/
theorem kinder [PinionAPI] (d : ℕ) {m : Meter} (ok : m.OK) (y : ℝ)
    {χ : X.C.Obj → ℂ} {v : X.C.Obj} {home : Set X.C.Obj}
    (h : (X.price I).BddCharge χ) (box : Rare (@Subtype.val _ home) v)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ k η, ∃ ε > 0, ∀ w,
      Return X ⟨d,I,0,m,k,η,ε,y⟩ home χ v w →
      ‖w - χ v‖ ≤ δ := by
  obtain ⟨K,nn,bound⟩ := h.bound
  obtain ⟨_,η,pos',test⟩ := box (show 0 < δ/(K+1) by positivity)
  obtain ⟨k,_,r⟩ := Spark.obtain d I 0

  obtain ⟨ε,works⟩ := r m ok η pos' y
  refine ⟨k,η,ε,works.pos,?_⟩
  rintro _ ⟨L,_,l,e,rfl⟩
  obtain ⟨G,p,f,_,t⟩ := works.offer l
  have small : (X.price I).mass (G.obj v) ≤ δ/(K+1) :=
    test _ f (fun i _ => t ⟨i.prop,rfl⟩)
  obtain ⟨_,tri⟩ := p v
  have diff : χ (L.output v) - χ v = χ (G.obj v) := by
    rw [← e,output,h.charge tri.ext]; abel
  rw [diff]
  refine (bound _).trans ((mul_le_mul_of_nonneg_left small nn).trans ?_)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith


/-- Closed convex hull by universal property on disks. -/
def Wrapped (f : ℂ → Prop) (w : ℂ) : Prop :=
  ∀ (a : ℂ) (b : ℝ), (∀ u, f u → ‖u-a‖ ≤ b) → ‖w-a‖ ≤ b

namespace Wrapped
omit [PricingAPI]
variable {f : ℂ → Prop}

lemma single {w} (h : f w) : Wrapped f w :=
  fun _ _ e => e _ h

lemma avg {ι : Type*} {s : Finset ι} {t : ι → ℝ} {g : ι → ℂ}
    (h : ∀ i ∈ s, Wrapped f (g i))
    (nn : ∀ i ∈ s, 0 ≤ t i) (e : ∑ i ∈ s, t i = 1) :
    Wrapped f (∑ i ∈ s, t i • g i) := by
  intro a b ok
  rw [show (∑ i ∈ s, t i • g i) - a = ∑ i ∈ s, t i • (g i - a)
    by simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,e,one_smul]]
  refine (norm_sum_le ..).trans (le_trans (b := ∑ i ∈ s, t i * b) ?_ ?_)
  · refine Finset.sum_le_sum (fun i hi => ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (nn i hi)]
    exact mul_le_mul_of_nonneg_left (h i hi a b ok) (nn i hi)
  · rw [← Finset.sum_mul,e,one_mul]

open Filter Topology
lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {g : ι → ℂ} {w}
    (t : Tendsto g l (𝓝 w))
    (h : ∀ᶠ i in l, Wrapped f (g i)) :
    Wrapped f w :=
  fun a b k => le_of_tendsto (t.sub_const a).norm (h.mono fun _ r => r a b k)

end Wrapped


theorem leading [PinionAPI] {m : Meter} {d : ℕ} {y : ℝ}
    {χ : X.C.Obj → ℂ} {v : X.C.Obj} {home : Set X.C.Obj} {w : ℂ}
    (ok : m.OK) (h : (X.price I).BddCharge χ)
    (box : Rare (@Subtype.val _ home) v)
    (through : ∀ k η ε, 0 < ε →
      Wrapped (Return X ⟨d,I,0,m,k,η,ε,y⟩ home χ v) w) :
    w = χ v := by
  rw [← sub_eq_zero,← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add ?_) (norm_nonneg _)
  intro δ pos
  rw [zero_add]
  obtain ⟨k,η,ε,ep,r⟩ := kinder d ok y h box pos
  exact through k η ε ep _ _ r

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
