module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Oven

/-!
# Uniform heating through staged homes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane Probe

variable [PricingAPI] {X : Dial}

/-- A directed system of homes covering a sufficient family. -/
structure HotRack (home : ℚ → Set X.C.Obj) : Prop where
  dir : Directed (· ⊆ ·) home
  rare (v) : Rare (@Subtype.val _ (⋃ s, home s)) v

/-- Heating works at increasing heights on larger sets of homes when
erosion is tolerated. Issues the full payroll of bounded charges. -/
def Smolders (d : ℕ) (height : ℚ → ℝ) (home : ℚ → Set X.C.Obj)
    {F G : Enh X.C X.C} (β : F ⟶ G) (r ξ : ℝ) : Prop :=
  ∀ s ε, ξ ≤ ε → Oven (X := X) d β r ε (height s) (home s)
    {χ | (X.price I).BddCharge χ}

variable {home : ℚ → Set X.C.Obj} {d : ℕ} {height : ℚ → ℝ} {m : Meter}

lemma Smolders.quote {F G : Enh X.C X.C} {β : F ⟶ G} {a c ξ r : ℝ}
    (h : Smolders (X := X) d height home β r ξ) (pos : 0 < r)
    (cl : m.Clutches X X G.h.obj a c r) :
    (publish d m height).Quote home ((underlying _ _).map β) a c ξ r :=
  fun s _ _ _ _ _ works ha hc hξ => (h s _ hξ _ _ _ _ _ _ _ pos ha hc cl).1 works

omit [PricingAPI] in
private theorem cover (h : Directed (· ⊆ ·) home)
    (s : Finset (⋃s, home s)) : ∃ t, ∀ v ∈ s, v.val ∈ home t := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert v s _ ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp v.prop
    obtain ⟨z, hz, hz'⟩ := h x y
    refine ⟨z, fun w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact hz' hy
    · exact hz (hx w hw)

/-- Variant of `kinder` with varying height; uniformity of leading estimate
over all services respecting a given bulletin and erosion tolerance. -/
theorem HotRack.earn [PinionAPI] (p : HotRack (X := X) home) (d : ℕ)
    (height : ℚ → ℝ) (ok : m.OK)
    {χ : X.C.Obj → ℂ} (h : (X.price I).BddCharge χ) (v : X.C.Obj)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ ε > 0, ∀ {F G : Enh X.C X.C} (β : F ⟶ G) {a c ξ r : ℝ},
      Smolders (X := X) d height home β r ξ → 0 < r →
      m.Clutches X X G.h.obj a c r → a ≤ ε → |c| ≤ ε → ξ ≤ ε →
      ‖r • χ (G.h.obj v) - χ v‖ ≤ δ := by
  obtain ⟨K,nn,bound⟩ := h.bound
  obtain ⟨s,η,pos',test⟩ := p.rare v (show 0 < δ/(K+1) by positivity)
  obtain ⟨t,ht⟩ := cover p.dir s
  obtain ⟨k,_,r⟩ := Spark.obtain d I 0
  obtain ⟨ε,works⟩ := r m ok η pos' (height t)
  refine ⟨ε, works.pos, ?_⟩
  intro F G β a c ξ r lit hr cl ha hc hξ
  obtain ⟨L,_,l,e,step⟩ := (lit t _ hξ _ _ I 0 k η _ hr ha hc cl).2 χ h v
  obtain ⟨H,p',f,_,j⟩ := works.offer l
  have small : (X.price I).mass (H.obj v) ≤ δ/(K+1) :=
    test _ f fun i hi => j ⟨ht i hi,rfl⟩
  obtain ⟨_,tri⟩ := p' v
  have diff : χ (L.output v) - χ v = χ (H.obj v) := by
    rw [← e, Flash.output,h.charge tri.ext]; abel
  rw [← step, diff]
  refine (bound _).trans ((mul_le_mul_of_nonneg_left small nn).trans ?_)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
