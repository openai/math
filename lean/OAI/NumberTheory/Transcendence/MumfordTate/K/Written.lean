module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.LevelOracle
public import OAI.NumberTheory.Transcendence.MumfordTate.K.AlgorithmDefs

/-!
# Level algorithms on period fraction inputs

Use the ability to write tuples of numbers on a common period torsor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.K

open Groups RSys Matrix Effective
open scoped KZScope

attribute [local instance] fieldRep

/-- Write a tuple on a single geometric system. -/
def CanWrite (p : Pred qbar HT) : Prop :=
  Can (ALL (ι : Type) [Fintype ι] [ERep ι], finData ι ⟶ₑ
    INPUT x : ι → ℂ,
    SOME (n : Type) [DecidableEq n] [Fintype n] [ERep n] (X : Space n),
      ensureE (p X)
        (finData n ∧ₑ getE (glEntries X.P) ∧ₑ
          INPUT i, FIND r : Poly n × Poly n, X.IsFraction (x i) r.1 r.2))

def LevelSpec (p : Pred qbar HT) (x : ℂ) (cb : ℕ × Bool) : Prop :=
  IsLeast {c | x ∈ (p.level c).periodField} cb.1 ∧
    (cb.2 = true ↔ x ∈ (p.level cb.1).periodRing)

/-- Both algorithms, format internal to the proof. -/
structure Internal (p : Pred qbar HT) : Prop where
  rel : Can (INPUT (c : ℕ) (x y : List ℂ), relOracle (ground p c y) x.get)
  level : Can (INPUT x : ℂ, FIND cb, LevelSpec p x cb)

variable [StructureTheory] [Chevalley] [ESATheory] [KZPI]
  {p : Pred qbar HT}

section Relations

variable [IntersectionTheory.{0}] [KZAPI]

theorem CanWrite.rel' (h : CanWrite p) (hp : p.GenericCategory) :
    Can (ALL (ι : Type) [Fintype ι] [ERep ι], finData ι ⟶ₑ
      INPUT (c : ℕ) (x : ι → ℂ), relOracle (p.level c).periodField x) := by
  eff_intro ι _ _ fd c x
  eff_obtain n _ _ _ X hX (data) := h ι x
  · eff
  · eff
  have hx (i) : x i ∈ X.pfld := by
    obtain ⟨_,hr,-⟩ := can_eFind_iff.mp (data.can.right.right.input (fd.can.of_finData i))
    exact hr.mem
  eff_apply can_level p hp.hasIntersection n X hX (hp.generic hX) ι c x hx <;> eff

theorem CanWrite.rel (h : CanWrite p) (hp : p.GenericCategory) :
    Can (INPUT (c : ℕ) (x y : List ℂ), relOracle (ground p c y) x.get) := by
  eff_intro c x y
  eff_apply can_ground (p.level c).periodField _ _ _ x.get y.get
  · unfold ground
    congr
    ext
    exact List.mem_iff_get.symm
  · eff
  · eff_apply (h.rel' hp)
    all_goals eff

end Relations

variable [IntersectionTheory.{0}] [MvIdealDec.{0,0}]

open Pred

omit [Chevalley] [ESATheory] [KZPI] [MvIdealDec] in
lemma level_regular (hp : p.GenericCategory) {n : Type} [DecidableEq n] [Fintype n]
    {X : Space n} (hX : p X)
    {c : ℕ} {z : ℂ} (hz : z ∈ X.pfld) (hc : z ∈ (p.level c).periodField) :
    z ∈ (p.level c).periodRing ↔ z ∈ X.palg := by
  rw [palg, ← periodRing_principal,
    ← hp.hasIntersection.contract (hp.toTensorClosed.level c) (p.level_le c),
    ← hp.hasIntersection.contract X.tensorClosed_principal
      (hp.toTensorClosed.principal_le hX),
    periodField_principal]
  exact (and_iff_left hc).trans (and_iff_left hz).symm

theorem CanWrite.level (h : CanWrite p) (hp : p.HCategory) :
    Can (INPUT z : ℂ, FIND cb, LevelSpec p z cb) := by
  classical
  have hg := hp.toGenericCategory
  eff_intro z
  eff_obtain n _ _ _ X hX (data) := h Unit (fun _ => z)
  · eff
  · eff
  eff_obtain r hr := data eff_snd eff_snd ()
  · eff
  have hm : ∃ c, z ∈ (p.level c).periodField := by
    obtain ⟨c,hc⟩ := hp.toWeighted.exists_gamma_bot hX
    exact ⟨c, matrixField_le_periodField (level_iff.mpr ⟨hX,hc⟩) hr.mem⟩
  let c := Nat.find hm
  have hc := Nat.find_spec hm
  eff_have : oracle X
  · eff_apply KZPI.oracle
    · eff
    eff_apply data eff_snd eff_fst
  eff_have : getE c
  · eff_apply can_nat_find
    eff_intro i
    rw [← (hg.detects hX).invariant i hr]
    eff_apply decide_invariant n X (hg.generic hX) <;> eff
  eff_have : getE (z ∈ X.palg)
  · eff_apply decide_regular n X _ _ _ hr <;> eff
  eff_use (c, decide (z ∈ X.palg))
  · eff
  · exact ⟨⟨hc, fun _ => Nat.find_min' hm⟩,
      decide_eq_true_iff.trans (level_regular hg hX hr.mem hc).symm⟩

theorem CanWrite.internal [KZAPI] (h : CanWrite p) (hp : p.HCategory) :
    Internal p :=
  ⟨h.rel hp.toGenericCategory, h.level hp⟩

end OAI.NumberTheory.Transcendence.MumfordTate.K
