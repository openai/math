module

public import OAI.NumberTheory.Langlands.BLine.Harm
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Study (a chart with perfected scalar germs)

This packages hypotheses on the scalar functions used in analytic variation in
the Jensen comparisons of P1 and applications in P4–5. The line and the local
curve charts should yield admissible studies. We always work over complete,
algebraically closed ground fields of positive characteristic. Here only
definitions and basic closure facts; see P1 Literal for the comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open BLine Filter Topology

/-- A study consists of an open subset of the tree and a notion of regularity
for functions on classical points. Germs use total functions `K → K` modulo
agreement at classical points near `x`. Only germs inside `region` are meaningful.

The additional predicate `Study.Admissible` ensures that locally these germs can
be approximated by perfected analytic functions on a projected star. -/
structure Study (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] where
  region : Set (BLine K)
  isOpen_region : IsOpen region
  germ : BLine K → Subalgebra K (K → K)
  germ_congr {x f g} : x ∈ region → f ∈ germ x → f =ᶠ[x.cn] g → g ∈ germ x
  eventually_germ {x f} : x ∈ region → f ∈ germ x → ∀ᶠ y in 𝓝 x, f ∈ germ y
  germ_inv {x f} : x ∈ region → f ∈ germ x →
    ∀ (c : ℝ), 0 < c → (∀ᶠ t in x.cn, c ≤ ‖f t‖) → f⁻¹ ∈ germ x
  germ_root {x f} : x ∈ region → f ^ ringExpChar K ∈ germ x → f ∈ germ x
  germ_tendsto_norm {x f} : x ∈ region → f ∈ germ x →
    ∃ c : ℝ, Tendsto (fun t ↦ ‖f t‖) x.cn (𝓝 c)

namespace Study

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] (S : Study K)

/-- Regular near a set. -/
def RegOn (V : Set (BLine K)) (f : K → K) : Prop :=
  ∀ x ∈ V, f ∈ S.germ x

/-- Subalgebra of functions regular near a set. -/
def reg (V : Set (BLine K)) : Subalgebra K (K → K) where
  carrier := {f | S.RegOn V f}
  add_mem' ha hb x hx := add_mem (ha x hx) (hb x hx)
  mul_mem' ha hb x hx := mul_mem (ha x hx) (hb x hx)
  algebraMap_mem' c x _ := (S.germ x).algebraMap_mem c

variable {S} {U V : Set (BLine K)} {f g : K → K}

theorem mem_reg : f ∈ S.reg V ↔ S.RegOn V f := Iff.rfl

theorem RegOn.mem (h : S.RegOn V f) : f ∈ S.reg V := h

theorem RegOn.mono (h : S.RegOn V f) (hs : U ⊆ V) : S.RegOn U f :=
  fun x hx ↦ h x (hs hx)

theorem regOn_const (a : K) : S.RegOn V (fun _ ↦ a) :=
  (S.reg V).algebraMap_mem a

theorem RegOn.add (hf : S.RegOn V f) (hg : S.RegOn V g) : S.RegOn V (f + g) :=
  add_mem hf.mem hg.mem

theorem RegOn.mul (hf : S.RegOn V f) (hg : S.RegOn V g) : S.RegOn V (f * g) :=
  mul_mem hf.mem hg.mem

theorem RegOn.neg (hf : S.RegOn V f) : S.RegOn V (-f) :=
  neg_mem hf.mem

theorem RegOn.sub (hf : S.RegOn V f) (hg : S.RegOn V g) : S.RegOn V (f - g) :=
  sub_mem hf.mem hg.mem

theorem RegOn.pow (hf : S.RegOn V f) (n : ℕ) : S.RegOn V (f ^ n) :=
  pow_mem hf.mem n

theorem RegOn.congr (hf : S.RegOn V f) (hr : V ⊆ S.region)
    (h : ∀ x ∈ V, f =ᶠ[x.cn] g) : S.RegOn V g :=
  fun x hx ↦ S.germ_congr (hr hx) (hf x hx) (h x hx)

/-! ### Stars -/

/-- Evaluation in the base coordinate. -/
def baseEval {R : Type*} [CommSemiring R] (F : Polynomial (Polynomial R)) (z : R) :
    Polynomial R :=
  F.map (Polynomial.evalRingHom z)

/-- A projected star. A box in the study that is presented as an étale
monogenic cover of another box on the line, satisfying:

* exact description and local homeomorphism on classical points;
* projection extends continuously, with preimage of boundary equal to boundary;
* regular coordinates, normalized equation and discriminant bounds.

Used on neighborhoods via `Spot`. We only need the description *on* the box,
not overconvergence.
-/
structure Star (S : Study K) where
  dom : Box K
  region : dom.set ⊆ S.region
  base : Box K
  outer_le : base.outer.r ≤ 1
  center_le : ‖base.outer.c‖ ≤ 1
  z : K → K
  u : K → K
  reg_z : S.RegOn dom.set z
  reg_u : S.RegOn dom.set u
  proj : BLine K → BLine K
  continuous_proj : ContinuousOn proj dom.set
  proj_pt (x : K) : pt x ∈ dom.set → proj (pt x) = pt (z x)
  maps_proj : Set.MapsTo proj dom.set base.set
  proj_bd {x : BLine K} : x ∈ dom.set → (proj x ∈ base.bd ↔ x ∈ dom.bd)
  F : Polynomial (Polynomial K)
  coeff_le (i j : ℕ) : ‖(F.coeff i).coeff j‖ ≤ 1
  monic : F.Monic
  degree_pos : 0 < F.natDegree
  equation (x : K) : pt x ∈ dom.set → (baseEval F (z x)).eval (u x) = 0
  surj {a b : K} : pt a ∈ base.set → (baseEval F a).eval b = 0 →
    ∃ x : K, pt x ∈ dom.set ∧ z x = a ∧ u x = b
  inj {x y : K} : pt x ∈ dom.set → pt y ∈ dom.set → z x = z y → u x = u y → x = y
  deriv_bound : ∃ c : ℝ, 0 < c ∧ ∀ x : K, pt x ∈ dom.set →
    c ≤ ‖(Polynomial.derivative (baseEval F (z x))).eval (u x)‖
  open_z (x : K) : pt x ∈ dom.set → 𝓝 (z x) ≤ Filter.map z (𝓝 x)

namespace Star

variable (A : Star S)

/-- Uniform approximation by perfected rational functions on the star
(on classical points); denominator bounded away from zero. -/
def Approx (f : K → K) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (P Q : Polynomial (Polynomial K)) (g : K → K) (c : ℝ), 0 < c ∧
      ∀ x : K, pt x ∈ A.dom.set →
        dist (f x) (g x) ≤ ε ∧
        g x ^ (ringExpChar K ^ m) * (baseEval Q (A.z x)).eval (A.u x) =
          (baseEval P (A.z x)).eval (A.u x) ∧
        c ≤ ‖(baseEval Q (A.z x)).eval (A.u x)‖

/-- Harmonic gauges are linear combinations of logs of perfected units. -/
def Gauged : Prop :=
  ∀ h : K → ℝ, HarmOn A.dom.set h →
    ∃ (c : ℝ) (n : ℕ) (a : Fin n → ℝ) (f : Fin n → K → K),
      (∀ i, A.Approx (f i) ∧ ∃ d : ℝ, 0 < d ∧ ∀ x : K, pt x ∈ A.dom.set → d ≤ ‖f i x‖) ∧
      ∀ x : K, pt x ∈ A.dom.set → h x = c + ∑ i, a i * Real.log ‖f i x‖

/-- `A` covers `b` with numerical margins. -/
def Covers (b : Box K) : Prop :=
  b.set ⊆ interior A.dom.set ∧
    ∀ x ∈ b.set, (A.proj x) A.base.outer.c < A.base.outer.r ∧
      ∀ d ∈ A.base.holes, d.r < (A.proj x) d.c

end Star

/-- `b` admits arbitrarily slight enlargement by stars with margins. -/
def Expandable (S : Study K) (b : Box K) : Prop :=
  ∀ V : Set (BLine K), IsOpen V → b.set ⊆ V →
    ∃ A : Star S, A.dom.set ⊆ V ∧ A.Covers b

/-- Basis hypotheses at a point. For `approx` we may choose the domain after
fixing finitely many scalar germs. For `expand` only the geometry matters;
no compatibility between enlargements requested. -/
structure Spot (S : Study K) (x : BLine K) : Prop where
  approx (s : Finset (K → K)) : (∀ f ∈ s, f ∈ S.germ x) →
    ∀ V ∈ 𝓝 x, ∃ A : Star S, A.dom.set ∈ 𝓝 x ∧ A.dom.set ⊆ V ∧
      A.Gauged ∧ ∀ f ∈ s, A.Approx f
  expand : ∀ V ∈ 𝓝 x, ∃ b : Box K, b.set ∈ 𝓝 x ∧ b.set ⊆ V ∧ S.Expandable b

/-- Study admissible for the Jensen comparisons. -/
def Admissible (S : Study K) : Prop :=
  ∀ x ∈ S.region, S.Spot x

end Study
end OAI.NumberTheory.Langlands
