module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Band

/-!
# Horizontal palette

Chamber pigment widths in static coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

namespace Rise

variable {l : S.Scope p} {I : Type} (g : Rise l I)

/-- Horizontal width pair, left and right slot components in static coordinates. -/
abbrev Palette := Bool → g.Panel → ℝ

def half (d : Bool) : g.Palette →ₗ[ℝ] (g.Panel → ℝ) := LinearMap.proj d

theorem half_apply (d x) : g.half d x = x d := rfl

def sectionAt (d : Bool) (i : I) : g.Palette →ₗ[ℝ] (S.clock.Panel → ℝ) where
  toFun x j := x d (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sectionAt_apply (d i x j) : g.sectionAt d i x j = x d (i,j) := rfl

def sumPair : g.Palette →ₗ[ℝ] (g.Panel → ℝ) :=
  g.half false + g.half true

theorem sumPair_apply (x) : g.sumPair x = x false + x true := rfl

def strip (s : I → Bool) : (g.Panel → ℝ) →ₗ[ℝ] g.Palette :=
  LinearMap.pi fun d => LinearMap.pi fun j =>
    if s j.1 = d then LinearMap.proj j else 0

theorem strip_apply (s x d j) :
    g.strip s x d j = if s j.1 = d then x j else 0 := by
  change (if _ then (LinearMap.proj j : (g.Panel → ℝ) →ₗ[ℝ] ℝ) else 0) x = _
  split <;> rfl

@[simp] theorem sumPair_strip (s x) :
    g.sumPair (g.strip s x) = x := by
  ext j
  rw [sumPair_apply, Pi.add_apply, strip_apply, strip_apply]
  cases s j.1 <;> simp

section
variable [DecidableEq I]

def ribbon (d : Bool) (i : I) : (S.clock.Panel → ℝ) →ₗ[ℝ] g.Palette :=
  LinearMap.pi fun d' => LinearMap.pi fun j =>
    if d = d' ∧ i = j.1 then LinearMap.proj j.2 else 0

theorem ribbon_apply (d i x d' j) :
    g.ribbon d i x d' j = if d = d' ∧ i = j.1 then x j.2 else 0 := by
  change (if _ then (LinearMap.proj j.2 : (S.clock.Panel → ℝ) →ₗ[ℝ] ℝ) else 0) x = _
  split <;> rfl

@[simp] theorem sectionAt_ribbon (d i x d' i') :
    g.sectionAt d' i' (g.ribbon d i x) = if d = d' ∧ i = i' then x else 0 := by
  ext j
  rw [sectionAt_apply, ribbon_apply]
  split <;> simp_all

theorem sum_ribbon [Fintype I] (x) : ∑ i : I, ∑ d, g.ribbon d i (g.sectionAt d i x) = x := by
  ext d ⟨i,j⟩
  simp only [Finset.sum_apply, ribbon_apply, sectionAt_apply]
  simp_rw [ite_and]
  simp

variable [Fintype I]

def width (s : I → Bool) :
    (g.Panel → ℝ) ≃ₗ[ℝ] ((g.shape s).Panel → ℝ) where
  toFun x j := x (g.panel s j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v j := v ((g.panel s).symm j)
  left_inv x := funext fun _ => congrArg x ((g.panel s).apply_symm_apply _)
  right_inv v := funext fun _ => congrArg v ((g.panel s).symm_apply_apply _)

theorem width_apply (s w j) : g.width s w j = w (g.panel s j) := rfl

end

/-- One slot in one chamber's strict cone. -/
def Prism (i : I) (d : Bool) (w : S.clock.Panel → ℝ) : Prop :=
  InBand p (fun j => w (((g.y i).arr d).panelEquiv j))

/-- Per-slot chambers have strict (or absent) components, not both absent. -/
def Bright (x : g.Palette) : Prop :=
  ∀ i, (∀ d, g.sectionAt d i x = 0 ∨ g.Prism i d (g.sectionAt d i x)) ∧
    (∃ d, g.Prism i d (g.sectionAt d i x))

variable {g} {i : I} {d : Bool} {u v : S.clock.Panel → ℝ}

theorem Prism.add (hu : g.Prism i d u) (hv : g.Prism i d v) :
    g.Prism i d (u + v) :=
  InBand.add hu hv

theorem Prism.add' (hu : g.Prism i d u) (hv : v = 0 ∨ g.Prism i d v) :
    g.Prism i d (u + v) := by
  rcases hv with rfl | hv
  · simpa
  · exact hu.add hv

theorem Prism.smul (hu : g.Prism i d u) {t : ℝ} (ht : 0 < t) : g.Prism i d (t • u) :=
  InBand.smul hu ht

open Filter
open scoped _root_.Topology

theorem Prism.eventually (hu : g.Prism i d u) :
    ∀ᶠ w in 𝓝 u, g.Prism i d w :=
  (show Continuous (fun w : S.clock.Panel → ℝ =>
    fun j => w (((g.y i).arr d).panelEquiv j)) from
    continuous_pi fun _ => continuous_apply _).continuousAt.eventually
      (InBand.eventually hu)

variable {x y : g.Palette}

theorem Bright.add (hx : g.Bright x) (hy : g.Bright y) : g.Bright (x+y) := by
  intro i
  simp only [map_add]
  constructor
  · intro d
    rcases (hx i).1 d with h|h
    · simpa only [h, zero_add] using (hy i).1 d
    · exact .inr (h.add' ((hy i).1 d))
  · obtain ⟨d,hd⟩ := (hx i).2
    exact ⟨d, hd.add' ((hy i).1 d)⟩

theorem Bright.smul (hx : g.Bright x) {t : ℝ} (ht : 0 < t) : g.Bright (t • x) := by
  intro i
  simp only [map_smul]
  constructor
  · intro d
    rcases (hx i).1 d with h|h
    · simp [h]
    · exact .inr (h.smul ht)
  · obtain ⟨d,hd⟩ := (hx i).2
    exact ⟨d, hd.smul ht⟩

/-- Carving: a bright palette absorbs a small static width,
provided the allocation of the perturbation to chamber sides is up to us. -/
theorem Bright.carve [Finite I] (hx : g.Bright x) (w : g.Panel → ℝ) :
    ∃ s, ∀ᶠ t : ℝ in 𝓝 0, g.Bright (x - t • g.strip s w) := by
  choose s hs using fun i => (hx i).2
  use s
  unfold Rise.Bright
  rw [eventually_all]
  intro i
  simp only [map_sub, map_smul]
  have e := (hs i).eventually
  have H : Tendsto (fun t : ℝ => g.sectionAt (s i) i x -
      t • g.sectionAt (s i) i (g.strip s w))
      (𝓝 0) (𝓝 (g.sectionAt (s i) i x)) := by
    simpa using! ((continuous_const (y := g.sectionAt (s i) i x)).sub
      (continuous_id.smul (continuous_const (y := g.sectionAt (s i) i (g.strip s w))))).tendsto
      (0 : ℝ)
  filter_upwards [H.eventually e] with t ht
  refine ⟨?_, s i, ht⟩
  intro d
  by_cases h : s i = d
  · subst d; exact .inr ht
  · have hz : g.sectionAt d i (g.strip s w) = 0 := by
      ext j; simp [sectionAt_apply, strip_apply, h]
    rw [hz, smul_zero, sub_zero]
    exact (hx i).1 d

end Rise

end OAI.NumberTheory.Langlands.LatticeModifications
