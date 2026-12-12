module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.PrefixProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MixBridge
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SpeedChart
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Fold

/-!
# Varying number of copies
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rotor

open Matrix
open scoped Kronecker

variable {R : Type} [RCLike R] {ι κ ν : Type}

structure Mixer.Valid [Fintype ι] [DecidableEq ι] (m : Mixer R ι) : Prop where
  continuous {κ : Type} : Continuous (m.mix (κ := κ))
  entries {κ ν : Type} {g : Matrix κ κ R} {h : Matrix ν ν R} {a b c d}
    (e : g a b = h c d) (i j : ι) : m.mix g (a,i) (b,j) = m.mix h (c,i) (d,j)
  one {κ : Type} [DecidableEq κ] : m.mix (κ := κ) 1 = 1
  mul {κ : Type} [Fintype κ] (g h : Matrix κ κ R) :
    m.mix (g * h) = m.mix g * m.mix h
  rotate {κ : Type} [Fintype κ] [DecidableEq κ] {g : Matrix κ κ R}
    (h : star g * g = 1) : star (m.mix g) * m.mix g = 1

-- As PeriodBounds.MarkedSystems.Polarizations.LimitCalculus tensor map
lemma mix_cont (ι : Type) : Continuous (mixMatrix ι : Matrix κ κ R → _) :=
  continuous_matrix fun i j =>
    (continuous_id.matrix_elem i.1 j.1).mul continuous_const

lemma mix_one [DecidableEq κ] (ι : Type) [DecidableEq ι] :
    mixMatrix ι (1 : Matrix κ κ R) = 1 := by simp [mixMatrix_eq]

lemma realm_valid (ι : Type) [Fintype ι] [DecidableEq ι] :
    (realm ι).Valid where
  continuous := mix_cont _
  entries e i j := by simp [realm,mixMatrix,e]
  one := mix_one _
  mul := MaxwellSpeed.mix_mul ι
  rotate := mix_rotate _

-- cf. spin calculation in Speed.Chart
lemma rotate_submatrix [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
    (e : ν ≃ κ) {g : Matrix κ κ R} (h : star g * g = 1) :
    star (g.submatrix e e) * g.submatrix e e = 1 := by
  rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
      ← star_eq_conjTranspose, h]
  simp

lemma dream_valid (ι : Type) [Fintype ι] [DecidableEq ι] :
    (dream ι).Valid where
  continuous := (continuous_realify.comp (mix_cont ι)).matrix_reindex ..
  entries e i j := by simp [dream_entry,realify,e]
  one := by simp [dream_real, realify_one, mix_one]
  mul g h := by rw [dream_real, dream_real, dream_real, realify_mul, MaxwellSpeed.mix_mul]; simp
  rotate h := by
    rw [dream_real]
    exact rotate_submatrix _ (mix_rotate ι (realify_rotate h))

def Mixer.lights (m : Mixer R ι) : Lights ι := fun n =>
  {G | ∃ g : Matrix (StateBlocks n) (StateBlocks n) R, star g * g = 1 ∧ G = m.mix g}

variable [Fintype ι] [DecidableEq ι] {m : Mixer R ι}

lemma lights_valid {r : Lights ι} (h : NaturalPrefixActions r) :
    ∃ (R : Type) (_ : RCLike R) (m : Mixer R ι), m.Valid ∧ r = m.lights := by
  cases h with
  | real ι => exact ⟨_, inferInstance, _, realm_valid ι, rfl⟩
  | complex α =>
    -- as dream
    classical
    rename_i F E
    have : Finite α :=
      Finite.of_injective (fun i => (i,false)) (fun _ _ h => congrArg Prod.fst h)
    let := Fintype.ofFinite α
    obtain rfl : F = instFintypeProd _ _ := Subsingleton.elim ..
    obtain rfl : E = instDecidableEqProd := Subsingleton.elim ..
    exact ⟨_, inferInstance, _, dream_valid α, rfl⟩

namespace Mixer.Valid

variable (h : m.Valid)
include h

lemma zero {g : Matrix κ κ R} {a b} (h0 : g a b = 0) (i j : ι) :
    m.mix g (a,i) (b,j) = 0 := by
  rw [h.entries (h0.trans (show 0 = (1 : Matrix Bool Bool R) false true from by simp)), h.one]
  simp

lemma submatrix (e : ν ≃ κ) (g : Matrix κ κ R) :
    m.mix (g.submatrix e e) =
      (m.mix g).submatrix (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  apply h.entries; rfl

lemma blocks (g : Matrix κ κ R) (k : Matrix ν ν R) :
    Matrix.reindex (Equiv.sumProdDistrib ..) (Equiv.sumProdDistrib ..)
      (m.mix (Matrix.fromBlocks g 0 0 k)) =
        Matrix.fromBlocks (m.mix g) 0 0 (m.mix k) := by
  ext (⟨_,_⟩ | ⟨_,_⟩) (⟨_,_⟩ | ⟨_,_⟩) <;>
    simp
  · apply h.entries; rfl
  · exact h.zero rfl ..
  · exact h.zero rfl ..
  · apply h.entries; rfl

lemma light_one (n) : 1 ∈ m.lights n :=
  ⟨1, by simp, h.one.symm⟩

lemma light_ortho {n G} (hG : G ∈ m.lights n) : star G * G = 1 := by
  obtain ⟨_,hG,rfl⟩ := hG
  exact h.rotate hG

lemma bit {n G} (e : StateBlocks (n+1) ≃ Bool × StateBlocks n)
    (hG : G ∈ m.lights n) : addBit e G ∈ m.lights (n+1) := by
  obtain ⟨g,hG,rfl⟩ := hG
  refine ⟨((1 : Matrix Bool Bool R) ⊗ₖ g).submatrix e e, rotate_submatrix e ?_, ?_⟩
  · exact (kronecker_mem_unitary (one_mem _) (mem_unitaryGroup_iff'.mpr hG)).1
  · ext ⟨a,i⟩ ⟨b,j⟩
    simp [addBit, Matrix.one_apply]
    split <;> rename_i eab
    · symm
      apply h.entries; simp [Matrix.one_apply, eab]
    · symm
      apply h.zero; simp [eab]

end Mixer.Valid

end Rotor

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
