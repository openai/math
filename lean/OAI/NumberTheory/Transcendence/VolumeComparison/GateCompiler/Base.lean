module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Eval
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.MetricVelocity
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.ProtectedRegister

/-!
# Baseline evaluation

Product of wire points, and basic bookkeeping toward
the common input theorem (offers for syntax bounds).

References and credits as in `Syntax`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel CAT Presentation Circuit PeriodBounds Filter
variable {ι : Type}

section
variable [OperatorBounds]

/-- Evaluation of a cable. -/
def Cable.eval (C : PriceSystem ι) :
    {X : Reg ι} → Cable X → Hall C (X.safe C.mood)
  | _, .O _ => hallO C _
  | _, .wire _ t => C.ghz _ (limUnder C.U t) (limUnder C.U t)
  | _, .tensor x y => x.eval C ⊠ y.eval C
  | _, .perm e x => run (AdmissibleGate.perm e) (x.eval C)

variable {G : Reg ι → Type*} {X : Reg ι}

/-- Apply an evaluated script. -/
def Script.play (C : PriceSystem ι) (σ : Program C.mood G)
    (x : Hall C (X.safe C.mood)) (s : Script G X) :=
  (s.eval σ).act C x

/-- A single endpoint from the baseline cable. -/
abbrev endpoint (C : PriceSystem ι) (σ : Program C.mood G) (b : Cable X) :=
  Script.play C σ (b.eval C)

end

namespace EvaluationScale

variable {G : Reg ι → Type*} {F : Reg ι → Type*} {X Y : Reg ι}

structure InputBounds (d : EvaluationScale ι) (n : ℕ) (x : Seed G X) : Prop where
  crew : d.crew n X
  tepid : x.Tepid d.ℓ d.L (n * d.k)
  depth : x.depth ≤ n

structure Bid (d : EvaluationScale ι) (n : ℕ) (x : Operand G F X) : Prop where
  offer : d.InputBounds n x.seed
  finalGate : x.finalGate.depth ≤ n

variable {d : EvaluationScale ι} {m n : ℕ} {x : Seed G X}

lemma InputBounds.mono (h : d.InputBounds n x) (l : n ≤ m) : d.InputBounds m x where
  crew := h.crew.more l
  tepid := h.tepid.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast l) d.hk.le)
  depth := h.depth.trans l

lemma InputBounds.clamp (h : d.InputBounds n x) : d.InputBounds n (x.clamp (n*d.k)) :=
  ⟨h.crew, (h.tepid.clamp (mul_nonneg (Nat.cast_nonneg _) d.hk.le)).tepid,
    by rw [Seed.depth_clamp]; exact h.depth⟩

lemma InputBounds.of_seg {u : ι → unitInterval} {y : Seed G X}
    (h : d.InputBounds n (x.seg u y)) :
    d.InputBounds n x ∧ d.InputBounds n y := by
  have h₀ := h.depth
  rw [Seed.depth] at h₀
  exact ⟨⟨h.crew, h.tepid.1, by omega⟩, ⟨h.crew, h.tepid.2, by omega⟩⟩

lemma InputBounds.of_tensor {y : Seed G Y}
    (h : d.InputBounds n (x.tensor y)) :
    d.InputBounds n x ∧ d.InputBounds n y := by
  have h₀ := h.depth
  rw [Seed.depth] at h₀
  exact ⟨⟨h.crew.fst, h.tepid.1, by omega⟩, ⟨h.crew.snd, h.tepid.2, by omega⟩⟩

lemma InputBounds.of_perm {e : ∀ i, X i ≃ Y i}
    (h : d.InputBounds n (x.perm e)) :
    d.InputBounds n x :=
  ⟨h.crew.perm (fun i => (e i).symm), h.tepid, (Nat.le_succ _).trans h.depth⟩

lemma InputBounds.of_gate {s : Script G X}
    (h : d.InputBounds n (x.gate s)) :
    d.InputBounds n x ∧ s.depth ≤ n := by
  have h₀ := h.depth
  rw [Seed.depth] at h₀
  exact ⟨⟨h.crew, h.tepid, by omega⟩, by omega⟩

lemma InputBounds.of_berth {B : Berth X} {y : Seed G B.extReg}
    (h : d.InputBounds n (B.seed y)) :
    d.crew n B.main ∧ d.InputBounds n y :=
  let k : d.InputBounds n ((Seed.O B.main).tensor y) := InputBounds.of_perm h
  ⟨k.crew.fst, k.of_tensor.2⟩

variable {a : Operand G F X}

lemma Bid.depth (h : d.Bid n a) : a.depth ≤ n :=
  max_le h.offer.depth h.finalGate

lemma Bid.mono (h : d.Bid n a) (l : n ≤ m) : d.Bid m a :=
  ⟨h.offer.mono l, h.finalGate.trans l⟩

lemma bid_iff : d.Bid n a ↔
    d.crew n X ∧ a.Tepid d.ℓ d.L (n * d.k) ∧ a.depth ≤ n :=
  ⟨fun h => ⟨h.offer.crew, h.offer.tepid, h.depth⟩,
   fun ⟨c,t,l⟩ => ⟨⟨c,t,a.seed_depth_le.trans l⟩, a.finalGate_depth_le.trans l⟩⟩

end EvaluationScale

end OAI.NumberTheory.Transcendence.VolumeComparison
