module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Foundry
public import OAI.NumberTheory.Langlands.LatticeModifications.BigMicro.Trunc
public import OAI.NumberTheory.Langlands.LatticeModifications.Icing

/-! # Resources and crew seats -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open CategoryTheory.Langlands

open Filter FieldSetup Pin Real
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

lemma trunc (k : ℕ) : ∀ᶠ m in Micro.growing, k < m.trunc :=
  Micro.via_big fun _ h => h.trunc.eventually (eventually_gt_atTop _)

variable {x : Chip} {L : Lathe S.clock x m} {g δ : ℝ} {n : ℕ}
  {τ : Type} {P : τ → SeedPatch q s}
  {B : Roller L P u δ}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {D : Vox R p C} {f : Fleet R p}

variable [SemTensor C]

def Pass.crew {w : Chip} (A : Pass q s L.v m u g n t D w)
    {b : TrimBits} {k j : Fin m.trunc} {multi : Bool}
    (wk : b.work k) (wj : b.work j) (sep : multi = true → k.val ≠ j.val)
    (power : A.Power k L.a)
    (cold : D.Cold w m (m.coldBank j multi) P t u L.v (u * L.top)) :
    Crew B g n t D w b where
  pass := A
  k := k
  power := power
  bank := _
  radial := by simpa
  keep := by
    unfold Micro.coldBank
    split <;> simp [Finset.insert_subset_iff, wj]
  disjoint := by
    unfold Micro.coldBank
    split
    · rename_i h
      have ne : k ≠ j := fun e => sep h (congrArg Fin.val e)
      simp [ne]
    · simp
  cold := cold

omit [GenericKit] in
lemma delta {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0 : ℝ), δ ≤ 1/2 ∧ δ ≤ ε/6 :=
  ⟨_, by exact lt_min (by norm_num) (div_pos he (by norm_num)),
    min_le_left ..,min_le_right ..⟩


variable [VelocityKit.{0}]

structure Season (f : Fleet R p) (l : S.Scope p) : Prop where
  rig : f.Rigorous
  rank {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C]  {V : Vocalist R p C} :
    V.Valid → V.vox.RankLaw
  ok : S.OkLie
  hh : l.HeightLaws
  axis : ∀ q : l.Quake, q.Axis
  trade : f.TradeLaw
  sh : f.Shutters
  clarity : f.Clarity l
  radial : f.IsRadial S

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
