module

public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Bite

/-!
# Contact pricing law

Convert an artifact (including its slate and earnings guarantee)
to the actual fixed-tier bite. Requires passes for the slate
in a given offset region. Uniformity is with respect to
the slate, region, and even station: only static program data are
used to bound ρ, specify a neighborhood of the center, and choose the tier.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catkin

open Link Insertion _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  [GenericKit.{0}] {N : LabelKit} {R : RateAtlas N} [Serre.Available.{0}]

def Program.Forces {L : Patch l} {h : L.Fit} {K : Type}
    (M : Program h K) (f : Fleet R p) (d δ ρ : ℝ) (Ω : Set (Offset S.n F)) (n : ℕ) : Prop :=
  ∀ {I y} {U : UFrame I} [U.CI] {r : Station I l y} {A} (T : f.Round I)
    (_ : r.Valid U A) (a : L.Around d δ r A) (hv : T.Valid r U A)
    (v : Viewport U) (_ : ∀ i, v.width i = 1)
    (D : L.Deletion r A δ (1-M.a)),
    let c := r.capsule T.D (f.gears S.chassis) D.keep A
    ∀ add B H fee, M.height ρ ≤ H → M.RawPass Ω ρ add B →
      (∀ valid, Artifact a
        ((T.cap r A).book hv v).book.surface ((c.book valid v).book.surface)
        B M.t add M.step (M.κ * ρ) H fee) →
      fee ≤ clip
        ((T.cap r A).reel hv v (r.berth U A n)
          L.base L.arm L.w (M.depth ρ) Ω (M.height ρ))
        ⊥ (raise M.step (M.κ * ρ))

def Law (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {L : Patch l} {h : L.Fit} {K : Type} [Finite K] (M : Program h K), M.Good →
    ∀ d > 0, ∃ rmax > 0, ∀ ρ ∈ Set.Ioc 0 rmax,
      ∃ V ∈ 𝓝 M.g₀, ∃ δmax > 0, ∃ n, ∀ Ω ⊆ V, ∀ δ ∈ Set.Ioc 0 δmax,
        M.Forces f d δ ρ Ω n

end OAI.NumberTheory.Langlands.LatticeModifications.Catkin
