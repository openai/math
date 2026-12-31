module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Equipment
public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Shelter
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Weave
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Actions
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Scanner
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Assembly
import OAI.NumberTheory.Langlands.LatticeModifications.VocalExaminer
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank

/-!
# A day of score transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan

open CategoryTheory.Langlands
open scoped Ac

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]

variable [Subsingleton (Eval C)]

variable {N : Ac.{0}} [Tensor N]
variable {J : TFun N (FB C)}

variable [VelocityKit.{0}] [BT.AptAPI.{0}]
variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}

open Stack Real

variable {v : Vocalist R p C}

omit [Subsingleton (Eval C)] [VelocityKit] [BT.AptAPI] in
private lemma vacuous (E : Equipment J) {P : Type*} [IsEmpty P] {X : FB C}
    {k q : ℝ} (hk : 0 ≤ k) (x y : P → Cut X) :
    Couple J k q x y := by
  obtain ⟨A, _, a⟩ := E.supply k hk
  obtain ⟨B, w, b⟩ := E.supply _ zero_le_one
  exact ⟨⟨A, B, 0, 0, 0, (slice_zero ⊥).1, (slice_zero ⊥).1⟩,
    ⟨a, b, w⟩, fun p => isEmptyElim p⟩

private lemma chip {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
    (hv : v.Valid) (E : Equipment J) (w : ∀ A, Wired J (v.vox.wire A))
    {m : Micro} {x : Chip} {t : TrimBits} (scan : t.scan = true) {q s D : ℝ}
    (big : 2 ≤ m.lg) (air : v.vox.OnAir h x m)
    (pay : Paid m D q) (bound : |s| ≤ D)
    {P : Type*} (song : P → ∀ l, h.Songs p m l) (clear : ∀ z, (song z none).Clear) :
    Couple J (exp (-s)) q
      (fun z => v.vox.chip x t (song z) 0)
      (fun z => v.vox.chip x t (song z) s) := by
  rcases isEmpty_or_nonempty P with empty | ⟨⟨z⟩⟩
  · exact vacuous E (exp_pos _).le _ _
  obtain ⟨e, ⟨A, he⟩, stamp⟩ := hv.examiner_on_wire air big scan (clear z)
  obtain ⟨L, r, fit⟩ := scanner e E (he.symm ▸ w A) pay bound
  exact ⟨L, r, fun z => fit _ (stamp _ (clear z))⟩

structure Ready (D : Vox R p C) (r : Station I l y) (A : Badges) (n : ℕ)
    (q : ℝ) (i : I) (b : A) : Prop where
  big : 2 ≤ (r.micro i b).lg
  air : D.OnAir S.chassis (r.x b) (r.micro i b)
  pay : ∃ d, Paid (r.micro i b) d q ∧ |(r.s i).score b| ≤ d
  clear : ∀ z, r.Allows A n i z → (r.joints A i z b none).Clear

variable {r : Station I l y} {A : Badges} {n : ℕ} {i : I} {q : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
private lemma at_point
    (hv : v.Valid) (E : Equipment J) (w : ∀ T, Wired J (v.vox.wire T))
    (hq : 0 ≤ q) (ready : ∀ b, Ready v.vox r A n q i b) :
    Couple J ((r.s i).weight A) (q ^ Fintype.card A)
      (fun z : {z // r.Allows A n i z} => (mute r).cut v.vox ⊤ A i z.val)
      (fun z => r.cut v.vox ⊤ A i z.val) := by
  have weight : (r.s i).weight A = ∏ b : A, exp (- (r.s i).score b) := by
    rw [Schedule.weight, ← exp_sum, Finset.sum_neg_distrib, Finset.sum_coe_sort]
  let test (s : A → ℝ) (z : {z // r.Allows A n i z}) (b : A) :=
    v.vox.chip (r.x b) ((⊤ : Reserve).bits b) (r.joints A i z.val b) (s b)
  simp only [Station.cut_chip, weight]
  refine couple_weave v.rep (r.hooks R ⊤ A i) _ hq (test 0)
    (test (fun b => (r.s i).score b)) ?_
  intro b
  obtain ⟨big, air, ⟨_, pay, bound⟩, clear⟩ := ready b
  exact chip hv E w (t := (⊤ : Reserve).bits b) rfl big air pay bound
    (fun z : {z // r.Allows A n i z} => r.joints A i z.val b)
    (fun z => clear z.val z.property)

set_option backward.isDefEq.respectTransparency.types false in
lemma shade_point
    (hv : v.Valid) (E : Equipment J) (w : ∀ T, Wired J (v.vox.wire T))
    (attained : (J.seq (genT C)).wireSys.Attained)
    (hq : 0 ≤ q) (ready : ∀ b, Ready v.vox r A n q i b)
    {ε : ℝ} (he : 0 ≤ ε) (pow : 1 - ε ≤ q ^ Fintype.card A) :
    ∃ c : Canopy (r.bundle v.vox ⊤ A i) (r.bundle v.vox ⊤ A i),
      c.SetUp ((r.s i).weight A) ∧ ∀ z, r.Allows A n i z →
        c.Shelter ((mute r).cut v.vox ⊤ A i z) (r.cut v.vox ⊤ A i z)
          (ε * ((⊤ : Reserve).mass A (r.micro i) * (r.s i).weight A)) := by
  have bound (t : Station I l y) (z) :
      rk (t.cut v.vox ⊤ A i z) ≤
        (⊤ : Reserve).mass A (t.micro i) * (t.s i).weight A := by
    rw [← Station.quota_eq]
    exact (t.cut_le ⊤ A i hv.rankLaw z).trans (t.lot_le ..)
  obtain ⟨L, rate, fit⟩ := at_point hv E w hq ready
  refine ⟨_, rate.setup attained (w _), fun z hz => ?_⟩
  refine rate.shelter he ?_ (bound r z) ((fit ⟨z, hz⟩).mono pow)
  have one : ((mute r).s i).weight A = 1 := by
    simp [Schedule.weight, mute, muted]
  have h := bound (mute r) z
  rw [one, mul_one] at h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
