module

public import OAI.NumberTheory.Langlands.Jensen.TameDefs
public import OAI.NumberTheory.Langlands.Jensen.Curve

/-!
# Transport interface for Jensen samples

`Flue` identifies rows and relates points across a filtered family
of source systems and one target system. The target has the
limiting gap up to a scalar. Used to pass the primitive sample
tests through arithmetic changes, without having to represent
arbitrary testers along the change.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Jensen

open Filter BLine Rack
open scoped Topology

universe w

variable {I J : Type*} {D : I → Ac} [∀ i, Tensor (D i)] [∀ i, Rows (D i)]
  {C : Ac} [Tensor C] [Rows C]

/-- A transport. The two source index sets allow the same row
and link token to serve multiple samples (such as evaluations
over one index of a family of arithmetics). -/
structure Flue (F : Filter J) (σ : J → I) (S : ∀ j, LMS (D (σ j))) (T : LMS C) where
  Link : (∀ i, Row (D i)) → Row C → Type w
  Rel {B A} : Link B A → (∀ j, S j (B (σ j))) → T A → Prop

namespace Flue

variable {F : Filter J} {σ : J → I} {S : ∀ j, LMS (D (σ j))} {T : LMS C}

structure Valid (r : Flue F σ S T) (c : ℝ) : Prop where
  pos : 0 < c
  zero {B A} (k : r.Link B A) : r.Rel k (fun _ => 0) 0
  tends {B A} {k : r.Link B A} {x y u v} (hx : r.Rel k x u) (hy : r.Rel k y v) :
    Tendsto (fun j => c * gap (x j) (y j)) F (𝓝 (gap u v))
  sh {B A} {k : r.Link B A} {x u} (hx : r.Rel k x u) (t : ℝ) :
    r.Rel k (fun j => shift (x j) (t / c)) (shift u t)
  inf {B A} {k : r.Link B A} {x y u v} (hx : r.Rel k x u) (hy : r.Rel k y v) :
    r.Rel k (fun j => x j ⊓ y j) (u ⊓ v)
  mul {B A B' A'} (k : r.Link B A) (k' : r.Link B' A') :
    ∃ l : r.Link (fun i => B i * B' i) (A * A'),
      ∀ ⦃x y u v⦄, r.Rel k x u → r.Rel k' y v →
        r.Rel l (fun j => (S j).mul (x j) (y j)) (T.mul u v)

end Flue

section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {X : J → Type*} [∀ j, Lattice (X j)] [∀ j, Ranked (X j)] [∀ j, Zero (X j)]

/-- Equicontinuity at classical points and local uniform boundedness,
both asymptotic, measured in rank distance. -/
structure StableAlong (F : Filter J) (U : Set (BLine K)) (x : ∀ j, K → X j) : Prop where
  equi (z : K) (hz : pt z ∈ U) :
    Tendsto (fun a : J × K => rdist (x a.1 z) (x a.1 a.2)) (F ×ˢ 𝓝 z) (𝓝 0)
  bound (p : BLine K) (hp : p ∈ U) :
    ∃ M, ∀ᶠ a in F ×ˢ p.cn, rdist (x a.1 a.2) 0 ≤ M

end

namespace Flue

variable {F : Filter J} {σ : J → I} {S : ∀ j, LMS (D (σ j))} {T : LMS C}
  {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Lifting one generator. -/
structure Lift (r : Flue F σ S T) (U : Set (BLine K)) (g : ∀ j, Gens (S j) K)
    {A : Row C} (u : K → T A) : Prop where
  tame : TameOn U u
  rank : HarmOn U (fun z => rk (u z))
  witness : ∃ (B : _) (k : r.Link B A) (x : ∀ j, K → S j (B (σ j))),
    (∀ᶠ j in F, x j ∈ g j (B (σ j))) ∧
    (∀ z, pt z ∈ U → r.Rel k (fun j => x j z) (u z)) ∧
    StableAlong F U x

/-- Lifting a set of generators. -/
def Lifts (r : Flue F σ S T) (U : Set (BLine K)) (g : ∀ j, Gens (S j) K)
    (h : Gens T K) : Prop :=
  ∀ ⦃A⦄ ⦃u : K → T A⦄, u ∈ h A → r.Lift U g u

variable {r : Flue F σ S T} {U : Set (BLine K)} {g g' : ∀ j, Gens (S j) K}
  {h h' : Gens T K}

theorem Lift.mono {A : Row C} {u : K → T A} (H : r.Lift U g u)
    (hg : ∀ᶠ j in F, g j ≤ g' j) : r.Lift U g' u := by
  refine ⟨H.tame, H.rank, ?_⟩
  obtain ⟨B, k, x, hx, h₁, h₂⟩ := H.witness
  refine ⟨B, k, x, ?_, h₁, h₂⟩
  filter_upwards [hx, hg] with j hj hgj
  exact hgj _ hj

theorem Lifts.left (H : r.Lifts U g h) (hg : ∀ᶠ j in F, g j ≤ g' j) : r.Lifts U g' h :=
  fun _ _ hu => (H hu).mono hg

theorem Lifts.right (H : r.Lifts U g h) (hh : h' ≤ h) : r.Lifts U g h' :=
  fun _ _ hu => H (hh _ hu)

theorem Lifts.sup (H : r.Lifts U g h) (H' : r.Lifts U g' h') :
    r.Lifts U (fun j => g j ⊔ g' j) (h ⊔ h') := by
  rintro A u (hu | hu)
  · exact (H hu).mono (.of_forall fun _ => le_sup_left)
  · exact (H' hu).mono (.of_forall fun _ => le_sup_right)

end Flue

end OAI.NumberTheory.Langlands.Jensen
