module

public import OAI.NumberTheory.Langlands.LatticeModifications.Jasper.Booth.Cash
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Enact

/-!
# Relaying the meromorphic motion to portraits
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Jasper

set_option autoImplicit false

open Wall Shape Profile _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {A : Type} [CommRing A]

namespace Booth

open AlgebraicGeometry.Langlands

variable (m : Booth S F A)

open Berk Real

/-- Cash line. -/
def ray (a b : m.Scripts) (z : F.K) : m.Scripts :=
  fun i => a i + b i * m.jingle z

def Whole (a : m.Scripts) := ∀ i, ‖a i‖ ≤ 1

/-- The line fits over a disk of log-radius t, for a charge scaled by r. -/
structure Fits (a b : m.Scripts) (t r : ℝ) : Prop where
  base : m.Whole a
  dir : m.Whole b
  bounds (i) : ‖b i‖ * exp t ≤ exp (2*r)

@[simp] lemma ray_zero (a b : m.Scripts) : m.ray a b 0 = a := by ext; simp [ray]

@[simp] lemma ray_one (a b : m.Scripts) : m.ray a b 1 = a+b := by ext; simp [ray]

variable {D : Type} [NormedCommRing D] [NormedAlgebra F.K D]
  [IsUltrametricDist D] [CompleteSpace D] [Affinoid F.K D] [Nontrivial D]

local notation "Ω" => D →ₐ[F.K] F.K
local notation "Q" => F.perf D

/-! Lift a cash line along a coordinate. -/

private lemma pen_le (x : F.W) (q : Osc F) :
    ‖pen q x‖ ≤ ‖WB.of x‖ := by
  rw [pen,RingHom.comp_apply, ← q.incl.wb_of]
  exact q.incl.wb_bound _

private def pluck (F : FieldOver R.toGround) {D : Type} [NormedCommRing D]
    [NormedAlgebra F.K D] [IsUltrametricDist D] [CompleteSpace D] [Affinoid F.K D] [Nontrivial D]
    (Z : D) : (F.perf D).B :=
  Ban.of F.K D Z

private lemma weigh (Z : D) {t : ℝ} (h : ∀ z : Ω, ‖z Z‖ ≤ exp t) :
    ‖pluck F Z‖ ≤ exp t :=
  (Ban.norm_le_iff (exp_pos t).le).mpr (by simpa [pluck] using h)

private lemma feel (a b : F.W) (Z : D) (z : Ω) :
    m.t.theta ((F.eval z).wb
      (pen Q a + pen Q b * WB.teich R.p (pluck F Z))) =
      m.offer a + m.offer b * m.jingle (z Z) := by
  have p (x) : (F.eval z).wb (pen Q x) = WB.of x :=
    RingHom.congr_fun (pen_hom (F.eval z)) x
  have e : (F.eval z).wb (WB.teich R.p (pluck F Z)) = WB.teich R.p (z Z) := by
    rw [Osc.Hom.wb, WB.map_teich]
    exact congrArg (WB.teich R.p) (Ban.eval_of z Z)
  rw [map_add, map_mul, p, p, e, map_add, map_mul]
  rfl

variable {m} {a b : m.Scripts} {r t : ℝ}

private lemma lift_ray (hr : 0 ≤ r) (fit : m.Fits a b t r)
    (Z : D) (hZ : ∀ z : Ω, ‖z Z‖ ≤ exp t) :
    ∃ x : m.I → (F.perf D).WB, (∀ i, ‖x i‖ ≤ exp (2*r)) ∧
      ∀ z : Ω, m.t.theta ∘ ((F.eval z).wb ∘ x) = m.ray a b (z Z) := by
  choose c e _ using fun i => m.cash_lift (fit.base i)
  choose d f n using fun i => m.cash_lift (fit.dir i)
  refine ⟨fun i => pen Q (c i) + pen Q (d i) * WB.teich R.p (pluck F Z), ?_, ?_⟩
  · intro i
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      ((pen_bound Q _).trans (one_le_exp (by positivity))) ?_)
    refine (norm_mul_le ..).trans ?_
    rw [WB.norm_teich]
    exact (mul_le_mul ((pen_le _ Q).trans_eq (n i)) (weigh Z hZ) (norm_nonneg _) (norm_nonneg _)).trans
      (fit.bounds i)
  · intro z
    funext i
    rw [Function.comp_apply,Function.comp_apply,m.feel,e,f,ray]

lemma voyage {L} (ok : m.Allows L)
    (hr : 0 ≤ r) (fit : m.Fits a b t r)
    (Z : D) (hZ : ∀ z : Ω, ‖z Z‖ ≤ exp t) :
    ∃ p : m.C.Path D, p.tune.Size (L*r) ∧ p.Harbor (L*r) 0 ∧
      ∀ z : Ω, p.strings z = m.portrait (m.ray a b (z Z)) := by
  obtain ⟨x,h,e⟩ := lift_ray hr fit Z hZ
  obtain ⟨fee,sea⟩ := ok x hr h
  let p : m.C.Path D := {
    tune := m.sing Q x
    strings := fun z => m.portrait (m.ray a b (z Z))
    match_strings := fun z i => by
      rw [m.sing_map, ← e]
      exact m.sync_portrait _ i
  }
  exact ⟨p,fee,sea,fun _ => rfl⟩

variable (m)

abbrev Admissible (κ : ℝ) (u : m.C.Strings → ℝ) :=
  m.c.Flicker m.C m.t m.tag κ u

def prices (u : m.C.Strings → ℝ) (δ : ℝ) (x : m.Scripts) : Set ℝ :=
  {w | ∃ v, m.C.Near (.const δ) v (m.portrait x) ∧ u v = w}

/-- Arc superharmonicity is inherited by prices across charged portraits,
losing depth proportional to the charge. -/
structure Relay (u : m.C.Strings → ℝ) (κ L M cap : ℝ) : Prop where
  lift {D : Type} [NormedCommRing D] [NormedAlgebra F.K D]
    [IsUltrametricDist D] [CompleteSpace D] [Affinoid F.K D] [Nontrivial D]
    (curve : IsCurve D)
    {r δ t : ℝ} (hr : 0 ≤ r) (low : L*r ≤ cap) (hd : 0 < δ)
    {a b : m.Scripts} (fit : m.Fits a b t r)
    (Z : D) (hZ : ∀ z : D →ₐ[F.K] F.K, ‖z Z‖ ≤ exp t)
    (w : D →ₐ[F.K] F.K) {v}
    (at_w : v ∈ m.prices u (δ + M*r) (m.ray a b (w Z))) :
    ∃ f, Sampling.AW (inner F.K D) (κ*(L*r)) f ∧ f w = v ∧
      ∀ z, f z ∈ m.prices u δ (m.ray a b (z Z))

variable {m} {u : m.C.Strings → ℝ} {κ : ℝ}

lemma paradigm {δ} (hd : 0 < δ) {x : m.Scripts} {v}
    (n : m.C.Near (.const δ) v (m.portrait x)) :
    m.c.Paradigm m.C m.t m.tag v :=
  m.c.paradigm_of_showplace _ _ _ _ _ _ hd (m.in_showplace x n)

lemma relays {c L : ℝ} (bounds : MotionBounds S c) (ok : m.Allows L) (l : 0 ≤ L)
    (hu : m.Admissible κ u) : ∃ cap > 0, m.Relay u κ L (c*L) cap := by
  obtain ⟨cap,pos,arc⟩ := hu.arc
  refine ⟨cap,pos,⟨?_⟩⟩
  rintro D _ _ _ _ _ _ curve r δ t hr low hd a b fit Z hZ w v ⟨x,n,rfl⟩
  obtain ⟨p,s,h,e⟩ := voyage ok hr fit Z hZ
  rw [← e,mul_assoc] at n
  obtain ⟨q,hq,wq⟩ := bounds.perturb s hd (.refl _ _) n.symm.crossNear
  have near z : m.C.Near (.const δ) (q.strings z) (m.portrait (m.ray a b (z Z))) := by
    rw [← e]
    exact (hq.crossNear z).symm.near
  exact ⟨_,arc _ ⟨mul_nonneg l hr,low⟩ curve q (hq.harbor h) (fun z => paradigm hd (near z)),
    congrArg u wq,fun z => ⟨_,near z,rfl⟩⟩

end Booth

end OAI.NumberTheory.Langlands.LatticeModifications.Jasper
