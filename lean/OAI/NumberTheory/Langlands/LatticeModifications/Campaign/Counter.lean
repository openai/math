module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Cost
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxUpper
import OAI.NumberTheory.Langlands.LatticeModifications.Stand.BoxShape

/-!
# Toll bridge — wharf at box stands

Generic bankability from local stand bounds, for a single station word.
The registry and stands themselves are arbitrary; supplying these (and the
lag criterion) are separate issues.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Filter _root_.Topology Set Sampling FieldSetup MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type*} {Z : Finset ℕ}
  {U : UFrame I}


/-- Fixed-width completeness and ability to form envelopes upon clearing. -/
def FundCriterion {Y : Type*} [TopologicalSpace Y] {A : Type*}
    [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    (P : Surface Y A) : Prop :=
  CompleteThrough A ∧
  ∀ D, (∀ c : ℝ, ∃ a, P.Covers a D (fun _ => c)) → P.Rich D

variable {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

lemma fundCriterion {Y : I → Type*} [RankCC A] (complete : CompleteThrough A)
    (B : OrderSheet U Y A) :
    FundCriterion B.surface :=
  ⟨complete, fun _ => OrderSheet.rich_of_covers⟩

variable (r : Station I l y) (a : Badges)
  {J X D T : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  {G : Plaques J D}
  (v : Viewport U)
  (P : Surface (U.Sky (r.poses a)) A)

  (B : Registry (r.poses a) X D)
  (stand : Bill X D T → Stand r.v Z)

local notation "dim" => Fintype.card (S.Pegboard Z)

/-- Wharf with poles at the indicated stands. -/
def billWharf : Wharf P X D T where
  registry := B
  pole b R := (stand b).sky r a v (R • 1)

/-- Price factor, `sigma / dim!`. -/
def factor (Z : Finset ℕ) : ℝ :=
  r.s0.sigma a / (Fintype.card (S.Pegboard Z)).factorial

lemma factor_pos : 0 < factor r a Z :=
  div_pos (r.s0.sigma_pos a) (by positivity)

variable {r a v P}
lemma ask_tail (s : Stand r.v Z)
    (upper : s.Upper r a v P) (wing : 1 ∈ Crystal.wing s.cone)
    {R H : ℝ} (hR : 0 < R) (hH : 0 ≤ H) :
    TailLE (s.ask r a v P (R • 1) H) ⊥ (factor r a Z * (H / R) ^ dim * s.area) := by
  refine (upper.tail (s.goodCone.wing_smul hR wing) H).mono ?_
  rw [simplexVol]
  dsimp
  split
  · have := s.area_nonneg
    have := factor_pos (Z := Z) r a
    rw [mul_zero]
    positivity
  apply le_of_eq
  simp [factor, div_pow]
  ring


lemma billWharf_bankable {p : Port G X T} {area : T → ℝ}
    (fund : FundCriterion P)
    (upper : ∀ b, p.honest b → (stand b).Upper r a v P)
    (wing : ∀ b, p.honest b → 1 ∈ Crystal.wing (stand b).cone)
    (cost : ∀ b, (stand b).area = area b.foot) :
    (billWharf r a v P B stand).Bankable p area dim (factor r a Z) where
  nonneg := (factor_pos r a).le
  complete := fund.1
  rich := fund.2 _
  forms b hon _ hR := (upper _ hon).forms
    ((stand b).goodCone.wing_smul hR (wing _ hon))
  cost _ hon _ hR _ hH := cost _ ▸ ask_tail _ (upper _ hon) (wing _ hon) hR hH

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
