module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dvs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Pullback of divisors

Paper 3 § "Divisors and changes of variables". The linear map characterized by
the pullback formulas in terms only of poses and contact measures. Totalized by zero;
the class `DivPull` requires these formulas for all substitutions.
-/

@[expose] public section

noncomputable section

open CategoryTheory OAI.NumberTheory.Langlands.HeckeLFunctions OAI.NumberTheory.Langlands.TimeGroup
open scoped CompactlySupported

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

variable (G : Ground) {P Q : Permission G.Z}

/-- Characterization by markers. -/
structure IsDivPull (f : P ⟶ Q) (φ : Q.Dvs G.Pt →ₗ[ℝ] P.Dvs G.Pt) : Prop where
  unary (i : Fin Q.n) (h : C_c(G.Pt, ℝ)) :
    let j := f.sub.label i
    ∃ p, φ (Q.unary G.Pt i h) = P.unary G.Pt j.leg p ∧
      ∀ χ, p χ = scale j.z * h (j.z • χ)
  graph_lt (a : PairIdx Q.n) (b : CcOn (Q.perm a)) :
    let i := f.sub.label a.i
    let j := f.sub.label a.j
    ∀ h : i.leg < j.leg,
      ∃ p, φ (Q.graph G.Pt a b) = P.graph G.Pt ⟨_, _, h⟩ p ∧
        ∀ z, p.val z = scale i.z * b.val (i.z * z / j.z)
  graph_gt (a : PairIdx Q.n) (b : CcOn (Q.perm a)) :
    let i := f.sub.label a.i
    let j := f.sub.label a.j
    ∀ h : j.leg < i.leg,
      ∃ p, φ (Q.graph G.Pt a b) = P.graph G.Pt ⟨_, _, h⟩ p ∧
        ∀ z, p.val z = scale z⁻¹ * (scale i.z * b.val (i.z * z⁻¹ / j.z))
  graph_eq (a : PairIdx Q.n) (b : CcOn (Q.perm a)) :
    let i := f.sub.label a.i
    let j := f.sub.label a.j
    i.leg = j.leg →
      ∃ p, φ (Q.graph G.Pt a b) = P.unary G.Pt i.leg p ∧
        ∀ χ, p χ = scale i.z * ∫ d, b.val (i.z * d / j.z) ∂G.contact χ

open Classical in
/-- Pullback by the marker formulas. -/
def divPull (f : P ⟶ Q) : Q.Dvs G.Pt →ₗ[ℝ] P.Dvs G.Pt :=
  if h : ∃ φ, G.IsDivPull f φ then h.choose else 0

/-- The marker formulas hold and define a contravariant action. -/
class DivPull : Prop where
  spec {P Q : Permission G.Z} (f : P ⟶ Q) : G.IsDivPull f (G.divPull f)
  id (P : Permission G.Z) : G.divPull (𝟙 P) = LinearMap.id
  comp {P Q R : Permission G.Z} (f : P ⟶ Q) (g : Q ⟶ R) :
    G.divPull (f ≫ g) = (G.divPull f).comp (G.divPull g)
  mono {P Q : Permission G.Z} (f : P ⟶ Q) : Monotone (G.divPull f)

lemma divPull_spec [G.DivPull] (f : P ⟶ Q) : G.IsDivPull f (G.divPull f) :=
  DivPull.spec f

lemma divPull_id [G.DivPull] (P : Permission G.Z) : G.divPull (𝟙 P) = LinearMap.id :=
  DivPull.id _

lemma divPull_comp [G.DivPull] {R : Permission G.Z} (f : P ⟶ Q) (g : Q ⟶ R) :
    G.divPull (f ≫ g) = (G.divPull f).comp (G.divPull g) :=
  DivPull.comp _ _

lemma divPull_mono [G.DivPull] (f : P ⟶ Q) : Monotone (G.divPull f) :=
  DivPull.mono _

namespace IsDivPull

variable {G} {f : P ⟶ Q} {φ ψ : Q.Dvs G.Pt →ₗ[ℝ] P.Dvs G.Pt}

private lemma triple {A B : Type} {p q : A} {g : B → A} {r : B → Prop}
    (hp : ∃ y, p = g y ∧ r y) (hq : ∃ y, q = g y ∧ r y)
    (h : ∀ b b', r b → r b' → b = b') : p = q := by
  obtain ⟨b,rfl,hb⟩ := hp
  obtain ⟨b',rfl,hb'⟩ := hq
  rw [h b b' hb hb']

lemma unique (h : G.IsDivPull f φ) (h' : G.IsDivPull f ψ) : φ = ψ := by
  refine LinearMap.ext (fun p => ?_)
  rw [← Permission.sum_unary_graph p, map_add, map_add]
  apply congrArg₂ (· + ·)
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine triple (h.unary i _) (h'.unary i _) fun b b' hb hb' => ?_
    ext
    rw [hb, hb']
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rcases lt_trichotomy (f.sub.label a.i).leg (f.sub.label a.j).leg with hlt | he | hgt
    · refine triple (h.graph_lt a _ hlt) (h'.graph_lt a _ hlt) fun b b' hb hb' => ?_
      ext
      rw [hb, hb']
    · refine triple (h.graph_eq a _ he) (h'.graph_eq a _ he) fun b b' hb hb' => ?_
      ext
      rw [hb, hb']
    · refine triple (h.graph_gt a _ hgt) (h'.graph_gt a _ hgt) fun b b' hb hb' => ?_
      ext
      rw [hb, hb']

lemma divPull_eq (h : G.IsDivPull f φ) : G.divPull f = φ := by
  have he : ∃ φ, G.IsDivPull f φ := ⟨_, h⟩
  rw [divPull, dite_eq_left he]
  exact unique he.choose_spec h

end IsDivPull

variable [ContinuousConstSMul G.Z G.Pt]

/-- Pullback by a motion in the unary divisor space. -/
def turn (x : G.Z) : C_c(G.Pt, ℝ) →ₗ[ℝ] C_c(G.Pt, ℝ) :=
  scale x • CompactlySupportedContinuousMap.compLinearMap
    (Homeomorph.smul x).toCocompactMap

lemma turn_apply (x : G.Z) (h) (χ) :
    G.turn x h χ = scale x * h (x • χ) := rfl

lemma turn_one : G.turn 1 = LinearMap.id := by
  ext; simp [turn_apply]

lemma turn_mul (x y : G.Z) : G.turn (x * y) = (G.turn y).comp (G.turn x) := by
  ext
  simp only [turn_apply, LinearMap.comp_apply, mul_smul, scale_mul]
  rw [mul_comm (scale x), mul_assoc]

lemma turn_mono (x : G.Z) : Monotone (G.turn x) :=
  fun _ _ h _ => mul_le_mul_of_nonneg_left (h _) (scale_pos _).le

lemma divPull_unary [G.DivPull] (f : P ⟶ Q) (i : Fin Q.n) (h : C_c(G.Pt, ℝ)) :
    G.divPull f (Q.unary G.Pt i h) =
      P.unary G.Pt (f.sub.label i).leg (G.turn (f.sub.label i).z h) := by
  obtain ⟨p, hp, he⟩ := (G.divPull_spec f).unary i h
  rw [hp]
  exact congrArg _ (by ext; rw [he, turn_apply])

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
