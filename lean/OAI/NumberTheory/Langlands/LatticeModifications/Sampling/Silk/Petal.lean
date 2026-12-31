module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Shell
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Hoop

/-!
# Analytic shell sectors used in sm:sampler
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Silk

open AlgebraicGeometry.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}

def Around (ω : ℝ) (x : Vec r K) : Prop := (∀ i, x i ≠ 0) ∧ ∀ i, |heights x i| < ω

lemma around_of_spin {ω : ℝ} (hω : 0 < ω) {x : Vec r K} (hx : Spin x) : Around ω x :=
  ⟨hx.ne, fun i => by simpa [heights,hx i]⟩

variable (K r)

/-- Unit torus. -/
abbrev T := Hoop K (Fin r)
abbrev Leaf := HoopPt K (Fin r)

variable {K r}

def coords (x : Leaf K r) : Vec r K := x ∘ rim K
lemma spin (x : Leaf K r) : Spin (coords x) := hoop_pt_spin x

/-- The extended parameterization is analytic (on every tester). -/
def Flower (ω : ℝ) (F : Vec r K → Node r K) : Prop :=
  ∀ {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
    (x : Vec r A), (∀ z : A →ₐ[K] K, Around ω (z ∘ x)) →
    ∃ (y : Vec r A) (t : A), ∀ z : A →ₐ[K] K, F (z ∘ x) = ⟨z ∘ y,z t⟩

variable (S : Shell r K) (d : Vec r ℝ) (a : Vec r K)

/-- A sector (at a chosen depth). `node` is the parameterization on a unit torus,
`color` the finite map to normalized base coordinates. `enlarge` pulls back our
parameterization along an isogeny, after which the leading terms are pure powers.
`path` records a slight extension of this enlarged torus used to test slopes. -/
structure Petal where
  node : Leaf K r → Node r K
  here (x) : S.At d (node x)
  analytic : ∃ (y : Vec r (T K r)) (t : T K r), ∀ x, node x = ⟨x ∘ y,x t⟩
  color : T K r →ₐ[K] T K r
  dye (x) : (node x).y = a * coords (x.comp color)
  n : ℕ
  hue : Degree color n
  enlarge : T K r →ₐ[K] T K r
  e : ℕ
  slip : Degree enlarge e
  m : ℕ
  pos : 0 < m
  factor : n * e = m ^ r
  tint : Vec r K
  unit : Spin tint
  tinted (x : Leaf K r) :
    Blur (coords ((x.comp enlarge).comp color)) (tint * coords x ^ m)
  ω : ℝ
  width : 0 < ω
  path : Vec r K → Node r K
  flower : Flower ω path
  walk (x) : path (coords x) = node (x.comp enlarge)
  stay (x) : Around ω x → S.Has (path x) ∧
    (∀ i, heights (path x).y i = d i + m * heights x i)

structure Bouquet where
  I : Type
  [fin : Fintype I]
  petal : I → Petal S d a
  cover (x) : S.At d x → ∃ i y, (petal i).node y = x
  sum : ∑ i, ((petal i).n : ℝ) ≤ S.degree

attribute [instance] Bouquet.fin

def Opens : Prop := ∀ U ⊆ S.Ω, IsOpen U → U.Nonempty →
  ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧
    ∀ d ∈ W, (∀ i, vg K (d i)) → ∃ a, Nonempty (Bouquet S d a)

variable {S d a}

namespace Petal

lemma e_pos (P : Petal S d a) : 0 < P.e := by
  have := hoop_dom K (Fin r)
  exact P.slip.pos

lemma n_pos (P : Petal S d a) : 0 < P.n := by
  have := hoop_dom K (Fin r)
  exact P.hue.pos

lemma bleed {P Q : Petal S d a} {x y : Leaf K r}
    (h : ∀ i, ‖(P.node x).y i - (Q.node y).y i‖ < ‖(P.node x).y i‖) :
    Blur (coords (x.comp P.color)) (coords (y.comp Q.color)) := by
  intro i
  specialize h i
  rw [P.dye,Q.dye,Pi.mul_apply, Pi.mul_apply, ← mul_sub, norm_mul, norm_mul, spin] at h
  exact lt_of_mul_lt_mul_left h (norm_nonneg _)

lemma stain {Q : Petal S d a} {x y : Leaf K r}
    (h : Blur (coords ((x.comp Q.enlarge).comp Q.color)) (coords ((y.comp Q.enlarge).comp Q.color))) :
    Blur (coords x ^ Q.m) (coords y ^ Q.m) := by
  intro i
  have := ((Q.tinted x).symm.trans (h.trans (Q.tinted y))) i
  rwa [Pi.mul_apply,Pi.mul_apply,← mul_sub,norm_mul,Q.unit,one_mul] at this

end Petal

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Silk
