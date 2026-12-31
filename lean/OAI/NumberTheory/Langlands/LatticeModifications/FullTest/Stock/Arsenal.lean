module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestSyntax
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rack
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterRise
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Fan
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Casting

/-!
# Refill criteria for a usage policy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply

variable {I : Type} {M : Machine I}

namespace Stock
variable (S : Stock M)

/-- Optional inventory policy. -/
structure Ideal : Prop where
  empty : S.policy (fun _ => ∅)
  mono {A B} : S.policy B → (∀ᶠ i in S.U.f, A i ⊆ B i) → S.policy A
  union {A B} : S.policy A → S.policy B → S.policy (fun i => A i ∪ B i)

/-- For clearing and rank. -/
def Depot : Prop :=
  ∀ A, Usage S.U S.s.K S.F S.w.roles A →
    ∃ a : Stair M, a.Ready S.s S.w.roles A ∧
      ∀ w : Entry I Idle, a.Cash S.s w → S.policy (a.sample w).caster.text

abbrev Used := Usage S.U S.s.K S.F S.w.roles

section
variable {σ : Type} [Finite σ] {d : σ → ℕ}

def Paneled {i} {J : Type} [Finite J] (r : Rack M i J) : Prop :=
  ∃ β : Type, ∃ _ : Finite β, ∃ P : Panel (M.R i) J β,
    (∀ j d, (M.bench i).rank (P.spark j d).carrier = 1) ∧
    (∀ j, (P.word j).Plain) ∧
    ∃ z, r = P.rack z

/-- Grid with whole inventory admitted. -/
structure Prism (s : Lab.Stencil σ S.F) (A : Atlas M d) (o : Entry I Idle)
    (θ : σ → ℚ →+ Entry I Idle) : Prop where
  licit : A.Licit S.E o θ ⊥
  paneled a : ∀ᶠ i in S.U.f, Paneled ((A.axis a).rack i)
  used : S.Used A.whole
  policy : S.policy A.whole
  stencil : s = S.E.stencil o θ

def Grid (s : Lab.Stencil σ S.F) (d : σ → ℕ) : Prop :=
  ∃ (A : Atlas M d), ∃ o θ, S.Prism s A o θ
end

/-- A single fresh high Koszul string. Passive support. -/
def Spire : Prop :=
  ∀ z, S.E.head.cone.Pos (Lab.qr z) →
  ∀ A, Usage S.U S.s.K S.F S.w.roles A →
    ∃ l : Launch M Idle, l.OK S.E S.w.roles ⊥ ∧ apartFrom S.s A l.all ∧
      S.E.head.lab l.fee = z ∧ S.policy l.all ∧ S.Cord l.q l.fee

structure Arsenal (r : ℕ → ℕ) : Prop extends S.Ideal where
  depot : S.Depot
  spire : S.Spire
  axis (U) : S.Used U → ∃ A : Atlas M (S.F.degrees r), ∃ θ,
    S.Prism (S.F.window S.F) A 0 θ ∧ apartFrom S.s U A.whole ∧ A.origin = .unit _
  grid {σ : Type} [Fintype σ] (s : Lab.Stencil σ S.F)
    (hs : ∀ a, S.E.head.cone.Pos (Lab.qr (s.dir a))) :
    ∃ d, (∀ a, d a ≤ S.F.light r) ∧ S.Grid s d

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
