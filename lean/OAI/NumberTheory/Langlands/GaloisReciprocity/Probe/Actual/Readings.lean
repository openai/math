module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Actual.ActualPort
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ArchFloor
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Ledger
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.Param.Family
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
public import OAI.NumberTheory.Langlands.IndFiniteAPI
import OAI.NumberTheory.Langlands.Inflate
import OAI.NumberTheory.Langlands.ParamInd
import OAI.NumberTheory.Langlands.PadicIndices

/-! Rational ports read the actual Euler data. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Actual

open LocalWeil ParamFamily GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

public lemma readsArch :
    ReadsArch (fun P : Param K => (P.comp (π K)).locFamily.euler) := by
  intro P
  rfl


private lemma aug [IndFiniteAPI] (q : Nat.Primes)
    (P : Param (LocalWeil (bot q).Comp × SU2)) :
    P.augArtin (bot q).Comp = Real.log q.val * (P.comp ((lower q).prodMap (.id _))).artin := by
  have h := indFinite_map (arrow q) (continuous q)
  let f := (lower q).prodMap (.id SU2)
  have s : Function.Surjective f := fun (w,x) =>
    let ⟨y,hy⟩ := onto q w
    ⟨(y,x),Prod.ext hy rfl⟩
  have t := h.augArtin (P.comp f)
  rw [P.ind_comp_of_surjective (h.toGoodInd.prodMap .id) s] at t
  rw [t, Param.augArtin, absDiffExp_eq _ q.val, mul_comm]
  have d : diffExp ℚ_[q.val] ℚ_[q.val] = 0 :=
    have := absDiffExp_tower ℚ_[q.val] ℚ_[q.val]
    have := Nat.le_mul_of_pos_left (absDiffExp ℚ_[q.val]) (ramIndex_pos ℚ_[q.val] ℚ_[q.val])
    by omega
  simp [f, d]

variable [LocCompatible K]

private lemma pull (P : Param K) (q : Nat.Primes) :
    P.comp (port K q).loc =
      ((P.comp (π K)).locFamily.finite (bot q)).comp ((lower q).prodMap (.id _)) := by
  ext x; rfl

public lemma reads [IndFiniteAPI] [LocSM1 K] [EulerTheory] :
    Reads (fun P => (P.comp (π K)).locFamily.euler) (port K) where
  roots P q := by
    rw [pull, euler_roots]
    exact (Param.eulerRoots_comp_of_surjective _ _ (compatible_map ..) (onto q)).symm
  conductor P := by
    let Q := P.comp (π K)
    have h : Q.locFamily.CompatibleDim := ⟨fun _ => Q.dim_comp _,fun _ => Q.dim_comp _⟩
    rw [log_euler_conductor]
    simp_rw [pull, ← aug]
    have hu : Q.locFamily.AlmostUnramified := LocSM1.unram Q
    have t := bot.hasSum_iff.mpr (eulerLaws.hasSum_augArtin h hu)
    exact t

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Actual
