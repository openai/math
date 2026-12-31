module

public import OAI.NumberTheory.Langlands.PureStructure

/-!
# Primitive space and top

Identify top with the manuscript’s intrinsic primitive space (`def:primitive`).
In particular a bound using dimensions of tops (`prop:finitepairs`) agrees
with a bound using dimensions of primitive spaces.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WD

open Function Jordan WeilDegree

noncomputable section

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

/-- Sum of generalized eigenspaces selected by `p`. -/
def genSum (D : WD k W) (φ : W) (p : k → Prop) : Submodule k D :=
  ⨆ x : {x // p x}, Module.End.maxGenEigenspace (D.r.ρ φ) x.val

/-- Primitive space of length m + 1. For `def:primitive` use `Scale.all k`. -/
def primitiveSpace (D : WD k W) (s : Scale k) (w : ℝ) (φ : W) (m : ℕ) :
    Submodule k D :=
  D.genSum φ (fun x => s.hasNorm x ((q W : ℝ) ^ ((w - m) / 2))) ⊓ LinearMap.ker (D.N ^ (m + 1))

variable {D : WD k W}

/-- Initial vectors associated to a choice of lifts. -/
def Lifts.initial (l : D.Lifts) (m : ℕ) : (D.top m).Hom D.r :=
  (D.r.subtype _).comp (l.s m)

theorem Lifts.injective_initial (l : D.Lifts) (m : ℕ) : Injective (l.initial m) := by
  intro x y h
  exact LeftInverse.injective (l.spec m) (Subtype.ext h)

variable [IsAlgClosed k] {s : Scale k} {w : ℝ} {φ : W}

theorem mem_genSum_iff (p : k → Prop) [DecidablePred p] (x : D) :
    x ∈ D.genSum φ p ↔ weightEnd (D.r.ρ φ) (fun a => if p a then 1 else 0) x = x := by
  constructor
  · intro hx
    refine Submodule.iSup_induction _ (motive := fun y => weightEnd (D.r.ρ φ)
      (fun a => if p a then 1 else 0) y = y) hx ?_ (map_zero _) ?_
    · intro a y hy
      rw [weightEnd_apply _ _ hy, ite_eq_left a.2, one_smul]
    · intro y z hy hz
      rw [map_add, hy, hz]
  · intro hx
    rw [← hx]
    clear hx
    induction x using max_induction (D.r.ρ φ) with
    | gen a y hy =>
      rw [weightEnd_apply _ _ hy]
      split
      next ha =>
        rw [one_smul]
        exact Submodule.mem_iSup_of_mem ⟨a, ha⟩ hy
      · rw [zero_smul]
        exact zero_mem _
    | add y z hy hz =>
      rw [map_add]
      exact add_mem hy hz

/-- Vectors in grade-m weight space cannot already lie in filtration step m - 1. -/
private theorem disjoint_fil {m : ℕ} (h : D.PureFor s w) (hφ : deg φ = 1)
    (x : D) (h₁ : x ∈ D.genSum φ (fun a => s.hasNorm a ((q W : ℝ) ^ ((w - m) / 2))))
    (h₂ : x ∈ D.filSub (m - 1)) : x = 0 := by
  classical
  let i : (D.filRep (m - 1)).Hom D.r := D.r.subtype _
  let f := fun a => if s.hasNorm a ((q W : ℝ) ^ ((w - m) / 2)) then (1 : k) else 0
  have hz : weightEnd ((D.filRep (m - 1)).ρ φ) f = 0 := by
    rw [← map_zero (weightEnd _)]
    refine FRep.weightEnd_congr _ _ (fun a ha => ite_eq_right (fun bad => ?_))
    obtain ⟨j, hj, ha⟩ := D.root_fil ha
    have hh := (h.gr j).hasNorm (D.openKer_gr j) ha
    rw [hφ, Int.cast_one, one_mul] at hh
    have hj' : (j : ℝ) = m := sub_right_inj.mp (s.unique_weight W hh bad)
    have : j = m := by exact_mod_cast hj'
    omega
  rw [mem_genSum_iff] at h₁
  rw [← h₁]
  change weightEnd _ f (i ⟨x, h₂⟩) = 0
  rw [← i.semiconj_weightEnd, hz]
  exact map_zero i

theorem primitiveSpace_eq (h : D.PureFor s w) (l : D.Lifts) (hφ : deg φ = 1) (m : ℕ) :
    D.primitiveSpace s w φ m = LinearMap.range (l.initial m).toLinearMap := by
  classical
  have good (y : D.top m) : l.initial m y ∈ D.primitiveSpace s w φ m := by
    refine ⟨?_, (l.s m y).2⟩
    let f := fun a => if s.hasNorm a ((q W : ℝ) ^ ((w - m) / 2)) then (1 : k) else 0
    have hi : weightEnd ((D.top m).ρ φ) f = 1 := by
      rw [← map_one (weightEnd _)]
      refine FRep.weightEnd_congr _ _ (fun a ha => ite_eq_left ?_)
      have hh := (h.top m).hasNorm (D.openKer_top m) ha
      rwa [hφ, Int.cast_one, one_mul] at hh
    apply (mem_genSum_iff ..).mpr
    rw [← (l.initial m).semiconj_weightEnd, hi]
    rfl
  apply le_antisymm
  · intro x hx
    let z : D.kerPowRep (m + 1) := ⟨x, hx.2⟩
    let y := D.mkTop m z
    refine ⟨y, sub_eq_zero.mp (disjoint_fil h hφ _ (sub_mem (good y).1 hx.1) ?_)⟩
    apply (D.mkTop_eq_zero (l.s m y - z)).mp
    rw [map_sub, l.spec]
    exact sub_self _
  · rintro x ⟨y, rfl⟩
    exact good y

theorem finrank_primitiveSpace (h : D.PureFor s w) (hφ : deg φ = 1) (m : ℕ) :
    Module.finrank k (D.primitiveSpace s w φ m) = (D.top m).dim := by
  obtain ⟨l⟩ := (PureStructure.split h).lifts
  rw [primitiveSpace_eq h l hφ,
    LinearMap.finrank_range_of_inj (show Injective ⇑(l.initial m).toLinearMap from
      l.injective_initial m)]
  rfl

end

end OAI.NumberTheory.Langlands.WD
