module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.View
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Env
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.QuadraticTails

/-!
# Transport on the sampling circles after taking cloud limit

*Arithmetic estimates* 11.3. Fix the family, embeddings and the two depths.
Use root phases (including the sheet choice).
`Wave`: compatibility of cloud action with varying phases.
Uniformity for distances on states with a quadratic-tail budget;
*modulo shifts* is automatic since the actions respect shifts.
`Ripple`: this holds for the actual normalized steps and gates built
from them. No charge in the continuity estimate for representation
dimension. Charges, temperatures and distances are kept in the common
through-replicated data convention. To use manuscript macroscopic units,
divide by R (Lean signal); to use raw units divide by the square root of
replica number.

The gate and its inverse each have a bounded-depth formula; steps have
mode widths comparable to R/t, t the charge. Complexity bound L.
Full embedding arithmetic evaluation through `pilot` in
`FourierGates.PrescribedBranch.action`, with cost bound and existence of the absolute
evaluations on this domain.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems CompositeHeights PuiseuxBounds FourierGates VolumeComparison Puiseux
open OAI.NumberTheory.Transcendence.Schanuel Presentation Filter _root_.Topology

variable {K ι : Type} [Field K]

attribute [local instance] OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.clipTail
/-- Compatibility and uniformity on prescribed arithmetic gates.
"Generic" in the predicates on the gates and in arithmetic parameters here. -/
structure Wave [OperatorBounds] (N : ℕ) (ε δ R : ℝ)
    (ℓ : PrescribedBranch K) (σ : K →+* ℂ) (F : Pod ι)
    (P : ∀ X : Reg ι, Fleet Bool K X → Prop) : Prop where
  fluid {X : Reg ι} (s : Script (Fleet Bool K) X) (hs : s.All P) (x : F.H X) :
    Fluid F.b.U (ℓ.action F σ s x)
  bound {X : Reg ι} (s : Script (Fleet Bool K) X) (hs : s.All P)
    (depth : s.depth ≤ N)
    (x : F.H X) (hx : Rapid x (hallO F.C _) (N * R) 0)
    (t t' : ι → Spin) (near : ∀ᶠ i in F.b.U, dist (t i) (t' i) ≤ δ) :
    dist (ℓ.action F σ s x t) (ℓ.action F σ s x t') ≤ ε * R

section
variable {A I : Type} [CommRing A] {B : I → Build A}
variable (m : Option (Sheet A)) (V : I → Finset A) (a : Rig B)

/-- Restricted steps, d (mode number) bounded below. Compare
`Rig.Steps` (a larger allowed seed set for growth and height). -/
inductive Nodes (norm : Bool) (lo : ℝ) (D : ℕ) :
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y], Matrix Y Y (Puiseux Bool qbar) → Prop where
  | step (j : a.J)
      {X : Type} [Fintype X] [DecidableEq X] (ρ : (a.W j).G →* Equiv.Perm X)
      {d l : ℕ} (lower : lo ≤ d) (width : d + l ≤ D)
      {x y : Option A} (hx : inside V (a.i j) x) (hy : inside V (a.i j) y)
      (p : a.Tip m j x) (q : a.Tip m j y) :
      Nodes norm lo D
        (step (B (a.i j)).C (a.W j).F (a.W j).kit HahnSeries.C ρ p.π q.π norm d l)

/-- Width bounds comparable to R/t; prescribe allowable gate families
(`Fleet`s) by membership in these knot classes after ascending. -/
def Built (L : ℕ) (α β R : ℝ) (φ : K →+* qbar) (F : Pod ι)
    (X : Reg ι) (g : Fleet Bool K X) : Prop :=
  ∀ᶠ i in F.b.U, Splice
    (Nodes m V a true (α * R / F.b.t i) ⌈β * R / F.b.t i⌉₊) L (upU φ (g i))

variable [Algebra ℚ A]

/-- A sampling surface at a stage. Frames ready; the heights and
growth theorem's `Bloom` property on an open around. -/
structure Surface (L : ℕ) (σ : qbar →+* ℂ) (S : Bool → ℝ) : Prop where
  ready (j : a.J) : Ready (B (a.i j)).C (a.W j).F (a.W j).kit a.b true
  bloom : ∃ H H₀, ∀ θ, ∀ᶠ y in 𝓝 (tint (mesh a.e) S θ),
    a.Bloom m V L σ (y true) (y false) H H₀

end

/-- Actual gate compatibility and uniform modulus in cloud.

Take arbitrary positive R (typically signal). Positivity suffices;
eventually through cloud the width scale R/t is large.
-/
structure Ripple : Prop where
  wave [OperatorBounds] {A I : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    {B : I → Build A} {m : Option (Sheet A)} {V : I → Finset A} {a : Rig B}
    {L : ℕ} {σ : qbar →+* ℂ} {S : Bool → ℝ} (surf : Surface m V a L σ S)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {K : Type} [Field K] (φ : K →+* qbar)
      (ℓ : PrescribedBranch K), ℓ.d = a.e → ℓ.S = S →
      ∀ {ι : Type} (F : Pod ι) {R : ℝ}, 0 < R →
      Wave N ε δ R ℓ (σ.comp φ) F (Built m V a L α β R φ F)
  rated {A I : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    {B : I → Build A} {m : Option (Sheet A)} {V : I → Finset A} {a : Rig B}
    {L : ℕ} {σ : qbar →+* ℂ} {S : Bool → ℝ} (surf : Surface m V a L σ S)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ C > (0:ℝ), ∀ {K : Type} [Field K] (φ : K →+* qbar)
      (ℓ : PrescribedBranch K), ℓ.d = a.e → ℓ.S = S →
      ∀ {ι : Type} (F : Pod ι) {R : ℝ}, 0 < R →
      ∀ (X : Reg ι) (g : Fleet Bool K X), Built m V a L α β R φ F X g →
        ∀ᶠ i in F.b.U, ∀ θ, (ℓ.port (σ.comp φ) θ).Rated (F.b.t i) (C * R) (g i)

lemma Wave.weaken [OperatorBounds] {N : ℕ} {ε δ R : ℝ}
    {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {F : Pod ι}
    {P Q : ∀ X : Reg ι, Fleet Bool K X → Prop}
    (h : Wave N ε δ R ℓ σ F P) (q : ∀ X g, Q X g → P X g) :
    Wave N ε δ R ℓ σ F Q where
  fluid s hs := h.fluid s (hs.imp q)
  bound s hs := h.bound s (hs.imp q)

section
variable {R : Type} [CommRing R] {P Q : Leaves R}

lemma knot_imp {L : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    {g : Matrix Y Y R}
    (hp : Knot P L g)
    (hq : ∀ {X : Type} [Fintype X] [DecidableEq X] {f : Matrix X X R}, P f → Q f) :
    Knot Q L g := by
  induction hp with
  | seed h => exact .seed (hq h)
  | perm => exact .perm _
  | single => exact .single ..
  | zero => exact .zero
  | neg _ h => exact h.neg
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | kron _ _ h k => exact h.kron k
  | reindex _ _ h => exact h.reindex _

lemma splice_imp {L : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    {g : (Matrix Y Y R)ˣ}
    (hp : Splice P L g)
    (hq : ∀ {X : Type} [Fintype X] [DecidableEq X] {f : Matrix X X R}, P f → Q f) :
    Splice Q L g :=
  ⟨knot_imp hp.1 hq, knot_imp hp.2 hq⟩

end

variable {A I : Type} [CommRing A] {B : I → Build A}
variable {m : Option (Sheet A)} {V : I → Finset A} {a : Rig B}
variable {norm : Bool} {lo : ℝ} {D : ℕ}
variable {Y : Type} [Fintype Y] [DecidableEq Y] {g : Matrix Y Y (Puiseux Bool qbar)}

lemma Nodes.steps (h : Nodes m V a norm lo D g) : a.Steps m V D g := by
  cases h with
  | step j ρ _ w hx hy p q => exact .step j ρ norm w hx hy p q

lemma Nodes.mono {lo' : ℝ} {D' : ℕ} (hl : lo' ≤ lo) (hD : D ≤ D')
    (h : Nodes m V a norm lo D g) : Nodes m V a norm lo' D' g := by
  cases h with
  | step j ρ l w hx hy p q => exact .step j ρ (hl.trans l) (w.trans hD) hx hy p q

lemma norm_tint_pow {J : Type} (e : J → ℕ+) (S : J → ℝ) (θ : J → Circle) (j : J) :
    ‖tint e S θ j‖^(e j).val = Real.exp (-S j) := by
  rw [norm_tint, rad, ← Real.exp_nat_mul, mul_neg,
    mul_div_cancel₀ _ (by exact_mod_cast (e j).pos.ne')]

lemma surface_of_yield [Algebra ℚ A]
    {L : ℕ} {span : SpanGear A} {gear : Gear A} {st : Stock}
    (yield : a.Yield m V L span gear st)
    (ready : ∀ j, Ready (B (a.i j)).C (a.W j).F (a.W j).kit a.b true)
    {σ : qbar →+* ℂ} {M₀ M : ℝ}
    (pre : Box m B (fun _ => ∅) a.b a.u span.T σ M₀)
    (box : Box m B V a.b a.u gear.T σ M)
    {S : Bool → ℝ}
    (hs : Real.exp (-S true) < gear.rs M)
    (hz : Real.exp (-S false) < span.rw M₀) :
    Surface m V a L σ S := by
  refine ⟨ready, gear.H M, st.H, fun θ ↦ ?_⟩
  let x := tint (mesh a.e) S θ
  have sx : ‖x true‖ < gear.rs M := by
    rw [← norm_tint_pow (mesh a.e) S θ true] at hs
    simpa [x, mesh, fuse] using hs
  have nx : x false ≠ 0 := norm_pos_iff.mp (by simp [x, norm_tint])
  have zx : ‖x false‖^a.e.val < span.rw M₀ :=
    lt_of_eq_of_lt (norm_tint_pow _ _ _ _) hz
  have s : ContinuousAt (fun y => y true) x := (continuous_apply _).continuousAt
  have z : ContinuousAt (fun y => y false) x := (continuous_apply _).continuousAt
  filter_upwards [s.norm.eventually (gt_mem_nhds sx), z.eventually_ne nx,
    (z.norm.pow ..).eventually (gt_mem_nhds zx)] with y sy ny zy
  exact yield.bloom pre box sy ny zy

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
