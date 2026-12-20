module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

/-- Flat extended by the horizontal dimension (first coordinate). -/
abbrev FloorSpace (E : Type) := WithLp 2 (ℝ × E)

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

structure Scene where
  Y : Type
  [zero : Zero Y]
  [scale : SMul ℝ Y]
  IsApt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : (E → Y) → Prop
  map_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a : E → Y} : IsApt a → a 0 = 0
  map_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a : E → Y} : IsApt a → ∀ {t : ℝ}, 0 ≤ t →
      ∀ v, a (t • v) = t • a v
  sub {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {a : E → Y} : IsApt a →
      ∀ f : F →ₗᵢ[ℝ] E, IsApt (a ∘ f)
  cover (y : Y) : ∃ a : ℝ → Y, IsApt a ∧ ∃ x, a x = y

namespace Scene

attribute [instance] zero scale

abbrev Site (S : Scene) := ℝ × S.Y

/-- An apartment. -/
structure Apt (S : Scene) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  y : E → S.Y
  property : S.IsApt y

variable {S : Scene}

/-- Core line. -/
def core (S : Scene) (r : ℝ) : S.Site := (r, 0)


/-- Horizontal translation. -/
def shift (r : ℝ) (x : S.Site) : S.Site := (x.1 + r, x.2)

/-- Unit horizontal vector. -/
def up (E : Type) [Zero E] : FloorSpace E := WithLp.toLp 2 (1,0)

/-- Pack coordinates. -/
abbrev xy {E : Type} (r : ℝ) (v : E) : FloorSpace E := WithLp.toLp 2 (r,v)

namespace Apt

def site (a : S.Apt E) (v : FloorSpace E) : S.Site := (v.fst, a.y v.snd)

def sub (a : S.Apt E) (f : F →ₗᵢ[ℝ] E) : S.Apt F :=
  ⟨a.y ∘ f, S.sub a.property f⟩

@[simp] theorem y_zero (a : S.Apt E) : a.y 0 = 0 := S.map_zero a.property

theorem y_smul (a : S.Apt E) {t : ℝ} (ht : 0 ≤ t) (v) :
    a.y (t • v) = t • a.y v :=
  S.map_smul a.property ht _

@[simp] theorem site_zero (a : S.Apt E) : a.site 0 = 0 :=
  Prod.ext rfl a.y_zero

theorem site_smul (a : S.Apt E) {t : ℝ} (ht : 0 ≤ t) (v) :
    a.site (t • v) = t • a.site v :=
  Prod.ext rfl (a.y_smul ht _)

theorem site_xy (a : S.Apt E) (r v) : a.site (xy r v) = (r,a.y v) := rfl

@[simp] theorem site_xy_zero (a : S.Apt E) (r) : a.site (xy r 0) = S.core r :=
  Prod.ext rfl a.y_zero


theorem site_shift (a : S.Apt E) (v r) :
    a.site (v + r • up E) = shift r (a.site v) := by
  simp [site, up, shift]

end Apt

omit [FiniteDimensional ℝ E] in
@[simp] theorem smul_up (r : ℝ) : r • up E = xy r 0 := by
  simp [xy, up, ← WithLp.toLp_smul]

theorem exists_y (y : S.Y) : ∃ (a : S.Apt ℝ) (v : ℝ), a.y v = y := by
  obtain ⟨a, h, v, hv⟩ := S.cover y
  exact ⟨⟨a,h⟩,v,hv⟩

theorem exists_site (x : S.Site) : ∃ (a : S.Apt ℝ), ∃ v, a.site v = x := by
  obtain ⟨a, v, hv⟩ := exists_y x.2
  exact ⟨a, xy x.1 v, Prod.ext rfl hv⟩

instance : Nonempty (S.Apt ℝ) := ⟨(exists_y (0:S.Y)).choose⟩

@[simp] theorem core_zero : S.core 0 = 0 := rfl

@[simp] theorem shift_core (r s : ℝ) : shift r (S.core s) = S.core (s+r) := rfl

@[simp] theorem shift_zero (x : S.Site) : shift 0 x = x := Prod.ext (add_zero _) rfl

theorem shift_shift (r s : ℝ) (x : S.Site) :
    shift s (shift r x) = shift (r+s) x :=
  Prod.ext (add_assoc ..) rfl


theorem smul_core {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    t • S.core s = S.core (t*s) := by
  let a : S.Apt ℝ := Classical.ofNonempty
  rw [← a.site_xy_zero, ← a.site_smul ht, ← a.site_xy_zero]
  simp [xy, ← WithLp.toLp_smul]

theorem smul_shift (t r : ℝ) (x : S.Site) :
    t • shift r x = shift (t*r) (t • x) :=
  Prod.ext (mul_add ..) rfl

@[simp] theorem one_smul_site (x : S.Site) : (1:ℝ) • x = x := by
  obtain ⟨a, v, rfl⟩ := exists_site x
  rw [← a.site_smul zero_le_one, one_smul]

@[simp] theorem zero_smul_site (x : S.Site) : (0:ℝ) • x = 0 := by
  obtain ⟨a, v, rfl⟩ := exists_site x
  rw [← a.site_smul le_rfl, zero_smul, a.site_zero]

theorem mul_smul_site {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : S.Site) :
    (s*t) • x = s • t • x := by
  obtain ⟨a, v, rfl⟩ := exists_site x
  rw [← a.site_smul (mul_nonneg hs ht), mul_smul, a.site_smul hs, a.site_smul ht]


/-- A nominal distance. -/
inductive Step : S.Site → S.Site → ℝ → Prop where
  | apt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (a : S.Apt E) (p q : FloorSpace E) : Step (a.site p) (a.site q) (dist p q)

theorem Step.nonneg {x y : S.Site} {r} (h : Step x y r) : 0 ≤ r := by
  cases h; exact dist_nonneg

theorem Step.refl (x : S.Site) : Step x x 0 := by
  obtain ⟨a,v,rfl⟩ := exists_site x
  simpa using apt a v v

theorem Step.symm {x y : S.Site} {r} (h : Step x y r) : Step y x r := by
  cases h with
  | apt a p q =>
    rw [dist_comm]
    exact apt a q p

/-- Nominal interpolation: 0,1,t. -/
inductive Mix (t : ℝ) : S.Site → S.Site → S.Site → Prop where
  | apt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (a : S.Apt E) (p q : FloorSpace E) :
      Mix t (a.site p) (a.site q) (a.site ((1-t) • p + t • q))

theorem Mix.refl (t : ℝ) (x : S.Site) : Mix t x x x := by
  obtain ⟨a,v,rfl⟩ := exists_site x
  simpa [← add_smul] using apt (t:=t) a v v


theorem Step.horiz (y : S.Y) (p q : ℝ) : Step (p,y) (q,y) (dist p q) := by
  obtain ⟨a,v,rfl⟩ := exists_y y
  have := apt a (xy p v) (xy q v)
  rw [WithLp.prod_dist_eq_of_L2] at this
  simpa [Apt.site, xy, Real.sqrt_sq dist_nonneg] using this

theorem Step.core (p q : ℝ) : Step (S.core p) (S.core q) (dist p q) :=
  Step.horiz 0 p q

theorem Mix.horiz (y : S.Y) (t p q : ℝ) : Mix t (p,y) (q,y) ((1-t)*p+t*q,y) := by
  obtain ⟨a,v,rfl⟩ := exists_y y
  simpa [Apt.site, xy, ← add_mul] using apt (t:=t) a (xy p v) (xy q v)

theorem Mix.core (t p q : ℝ) :
    Mix t (S.core p) (S.core q) (S.core ((1-t)*p+t*q)) :=
  Mix.horiz 0 t p q

end Scene

end OAI.NumberTheory.RankCircuits
