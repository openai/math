module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.WeakComparison

/-!
# Requiring comparison under literal pointwise packet hypotheses

We vary `WeakAt` for requiring the comparison for §§6–7 of
*Arithmetic estimates*:

* restrict to strictly increasing sequences of integer scales;
* work arbitrarily far out;
* require ordinary uniform convergence of packet points;
* charge exactly inequality (M1) on the entire sequence;
* only need the comparison if all plays lie in a valid neighborhood;
* home point required to participate, by the very identity.

`FullAt` quantifies over generating tuples, but the lower
cutoff can depend on the tuple, as well as on the exponent
window and the packet index type. See also further variants
for requiring comparison (e.g., controlling the supports).

Credits as in `Shanty`, `LevelReduction`: adapted from there,
including code.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Filter HodgeBounds MarkedSystems ArithmeticOrbits OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LimitStates _root_.Topology

variable {H : Hall} {I J τ : Type} {n : J → Type}

def MarkedOrbitBranch.HomeAt (b : MarkedOrbitBranch H I) (i : I) : Prop :=
  ∃ p : Pick b.leaf i, p.aut = RingEquiv.refl ℂ ∧ b.plays p = b.x

def MarkedOrbitBranch.In (b : MarkedOrbitBranch H I) (U : Set H.Mark) : Prop :=
  ∀ (i : I) (p : Pick b.leaf i), b.plays p ∈ U

def MarkedOrbitBranch.Price [Fintype τ] (b : MarkedOrbitBranch H I) (v : τ → H.A) (α k : ℝ) : Prop :=
  1 + Arith.affineHeight (b.pt ∘ v) + Real.log k ≤ b.leaf.δ * k ^ α

/-- Literal sequence of scales and packet data. -/
structure Scheduled [Fintype τ] (u : Ultrafilter ℕ)
    (v : τ → H.A) (α : ℝ) (U : Set H.Mark) (r : ℝ)
    (S : Scale ℕ) (k : LogScale S.U) (b : ℕ → MarkedOrbitBranch H I) : Prop where
  ultra : S.U = u
  scale : ArithmeticScale S k
  mono : StrictMono k.height
  high i : r < k.height i
  cluster : MarkedOrbitBranch.Clusters atTop b
  here i : (b i).In U
  home i : ∃ j, (b i).HomeAt j
  price i : (b i).Price v α (k.height i)

variable [Digit] [Arena.Facts] [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]

/-- Packetwise condition. -/
def FullAt (u : Ultrafilter ℕ) (want : Prop) (η : ℝ → ℝ)
    (V : ∀ j, Screen H (n j)) (N : ℕ) : Prop :=
  ∀ (I : Type) [Finite I] [Nonempty I] {α lo hi : ℝ}, Window α lo hi →
    ∀ {τ : Type} [Fintype τ] (v : τ → H.A), Algebra.adjoin H.E (Set.range v) = ⊤ →
    ∃ U ∈ 𝓝 H.zero, ∃ r,
      ∀ {S : Scale ℕ} {k : LogScale S.U} {b : ℕ → MarkedOrbitBranch H I},
      Scheduled u v α U r S k b →
      ∀ {D : Type} [Finite D] (q : D → Table S n → ℝ),
        (∀ d, Measurement (q d)) →
        ∃ A : Answer S k N (fun i => (b i).leaf),
          WeakTestAgreement want η lo hi q A (fun p j => (V j).score S b (A.pick p))

/-- This is indeed a weakening, compared to the all-scales variant. -/
theorem WeakAt.full {u : Ultrafilter ℕ} {want : Prop} {η : ℝ → ℝ}
    {V : ∀ j, Screen H (n j)} {N : ℕ} (m : LevelReduction) (hu : (u : Filter ℕ) ≤ atTop)
    (h : WeakAt u want η V N) : FullAt u want η V N := by
  intro I _ _ α lo hi w τ _ v hv
  refine ⟨Set.univ,univ_mem,0,?_⟩
  intro S k b sch D _ q meas
  have cluster : MarkedOrbitBranch.Clusters S.U b := by
    rw [sch.ultra]
    exact fun _ h' => (sch.cluster _ h').filter_mono hu
  refine h sch.ultra sch.scale w ?_ cluster q meas
  obtain ⟨_,sec⟩ := m.central H
  exact blade_of_m1 k _ (((m.cluster sec _ _).mp cluster).1) v hv
    (Eventually.of_forall sch.price)

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
