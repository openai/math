module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Match

/-!
# Uniformity in durations via sequence bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open CategoryTheory.Langlands

open scoped Ac

open Duration Supply Filter ArithmeticIntersections Arith

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}

variable [LengthComplete B.R.G]
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {Z : Finset ℕ}
variable [GenericKit.{0}] [VelocityKit.{0}] [SlopeTensor B.R] [NeutralTensor B.R]
  [(B.prime p).Central]
variable (f : Festival B T R) (e : EncoreSeat (B.prime p))
variable {I : Type} (r : Station I l y) (A : Badges) (U : UFrame I)

/-- Through duration discrepancy estimates on arbitrary sequences of widths and durations. -/
def Stamps : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∀ (H : I → ℝ) (d : I → Badge → ℝ),
    (∀ i, 0 < H i) →
    (∀ i, ∀ b ∈ A, (r.micro i b).peak * H i ≤ d i b) →
    ∀ᶠ i in U.f, ∀ x, r.Allows A n i x →
      ∀ {Ω h}, 0 ≤ Ω → h ≤ Ω → h ≤ H i →
        rdist (packet 0 (Duration.read f e (rectangle f r A d i x)) h)
          (cash (singRow f e (r.lab R ⊤ A i)) (genTail Ω h (r.cut (vox f e) ⊤ A i x))) ≤
        ε * ((⊤ : Reserve).mass A (r.micro i) * (r.s i).weight A) * max h 0

omit [HaveSys] [GenericKit] [VelocityKit] in
private lemma uniform {J α : Type} {u : Filter J} (r p : J → α → Prop)
    (ne : ∀ i, ∃ a, r i a)
    (seq : ∀ a : _ → _, (∀ i, r i (a i)) → ∀ᶠ i in u, p i (a i)) :
    ∀ᶠ i in u, ∀ x, r i x → p i x := by
  have h : ∀ i, ∃ a, r i a ∧ (p i a → ∀ x, r i x → p i x) := by
    intro i
    by_cases hp : ∀ x, r i x → p i x
    · obtain ⟨a,ha⟩ := ne i
      exact ⟨a,ha,fun _ => hp⟩
    · push Not at hp
      obtain ⟨a,ha,no⟩ := hp
      exact ⟨a,ha,fun h => (no h).elim⟩
  choose a ha test using h
  exact (seq a ha).mono test

open Terrain

lemma stamp_matches [Complete B.R] (t : I → Terrain l y) (t₀ : Terrain l y) (z : I → Badge → ℕ)
    (g : Stamps f e (land t t₀ z) A U) (n : ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ i in U.f, (inscription f e l y).Match (t i) (A.withZoom (z i)) n ε := by
  let r := land t t₀ z
  let ok := fun i (a : ℝ × (Badge → ℝ)) =>
    0 < a.1 ∧ ∀ b ∈ A, (r.micro i b).peak * a.1 ≤ a.2 b
  let k := fun i => ε * ((⊤ : Reserve).mass A (r.micro i) * (r.s i).weight A)
  let P := fun i (a : ℝ × (Badge → ℝ)) =>
    ∀ x, r.Allows A n i x → ∀ {Ω h}, 0 ≤ Ω → h ≤ Ω → h ≤ a.1 →
      discrepancy f e (t i) (A.withZoom (z i)) x a.2 Ω h ≤ k i * max h 0
  have seq : ∀ a : _ → _, (∀ i, ok i (a i)) → ∀ᶠ i in U.f, P i (a i) := by
    intro a ha
    exact g n ε pos (fun i => (a i).1) (fun i => (a i).2)
      (fun i => (ha i).1) (fun i => (ha i).2)
  have ne : ∀ i, ∃ a, ok i a :=
    fun i => ⟨(1, fun b => (r.micro i b).peak * 1), zero_lt_one, fun _ _ => le_rfl⟩
  filter_upwards [uniform ok P ne seq] with i h
  apply Fair.matches_sample
  intro x hx inx H pos d hd
  exact h (H,d) ⟨pos,hd⟩ x ⟨hx,inx⟩

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
