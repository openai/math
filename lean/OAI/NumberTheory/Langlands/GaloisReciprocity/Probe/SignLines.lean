module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Dial
public import OAI.NumberTheory.Langlands.GrunwaldAPI
public import OAI.NumberTheory.Langlands.GeoSign

import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.FRep.GlobalDescent
import OAI.NumberTheory.Langlands.RootsBasic

/-! Real sign toggles -/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Langlands

open Langlands.GlobalLanglandsGroup _root_.NumberField
open scoped Classical

variable [PeriodRings]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F]
    {ℓ : ℕ} [Fact ℓ.Prime]


private noncomputable def want (odd : InfinitePlace F → Prop) (v : InfinitePlace F) :
    AbsGal v.Comp →* QpBar ℓ where
  toFun g := if odd v ∧ g ≠ 1 then -1 else 1
  map_one' := by simp
  map_mul' g h := by
    by_cases b : odd v
    · by_cases bg : g = 1
      · simp [bg]
      by_cases bh : h = 1
      · simp [bh]
      simp [b, AbsGal.arch_mul bg bh, bg, bh]
    · simp [b]

variable [GrunwaldAPI]

omit [PeriodRings] in
private lemma signs_char (odd : InfinitePlace F → Prop) :
    ∃ χ : AbsGal F →* QpBar ℓ, IsOpen (χ.ker : Set (AbsGal F)) ∧ χ ^ 2 = 1 ∧
      ∀ v : InfinitePlace F, v.IsReal →
        χ v.galConj = if odd v then -1 else 1 := by
  let ψ : (v : Place F) → AbsGal v.Comp →* QpBar ℓ
    | .finite _ => 1
    | .infinite v => want odd v
  let s := Set.range (Place.infinite (K := F))
  have ho : ∀ v ∈ s, IsOpen ((ψ v).ker : Set (AbsGal v.Comp)) := by
    rintro _ ⟨v,rfl⟩
    have := AbsGal.finite_arch v.Comp
    exact @isOpen_discrete (AbsGal v.Comp) _ _ _
  have hp : ∀ v ∈ s, ψ v ^ 2 = 1 := by
    rintro _ ⟨v,rfl⟩
    ext g
    rw [MonoidHom.pow_apply]
    simp only [ψ, want, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply]
    split <;> simp

  obtain ⟨χ, ho', hp', he⟩ := GrunwaldAPI.exists_char ⟨2, Nat.prime_two⟩
    s (Set.finite_range _) ψ ho hp
  refine ⟨χ, ho', hp', fun v hv => ?_⟩
  have hd := AbsGal.archConj_ne_one
    (v.absDegree_comp.trans (InfinitePlace.mult_isReal ⟨_,hv⟩))
  refine (he (.infinite v) ⟨v,rfl⟩ _).trans ?_
  change (if odd v ∧ AbsGal.archConj v.Comp ≠ 1 then -1 else (1 : QpBar ℓ)) = _
  simp [hd]

variable [GeoAPI] [Lines K]

lemma signs_line (e : ClosureHom ℚ F) (ι : QpBar ℓ ≃+* ℂ)
    (odd : InfinitePlace F → Prop) :
    ∃ X, LineMatch ι X (aut K e ι X) 0 ∧ (∀ τ, X.ht τ = {0}) ∧
      ∀ v : InfinitePlace F, v.IsReal →
        ι (X.char v.galConj) = if odd v then -1 else 1 := by
  obtain ⟨χ, ho, hp, he⟩ := signs_char (ℓ := ℓ) odd
  have op : (FRep.line χ).OpenKer := by
    apply Subgroup.isOpen_mono _ ho
    intro g hg
    change χ g = 1 at hg
    rw [MonoidHom.mem_ker]
    refine LinearMap.ext fun x => ?_
    change χ g * x = x
    rw [hg, one_mul]

  have wt : (FRep.line χ).HasWeight ι 0 := by
    refine .of_forall fun v z hz => ?_
    rw [FRep.gFrobRoots, FRep.roots_line, Multiset.mem_singleton] at hz
    have h : z ^ 2 = 1 := by rw [hz, ← MonoidHom.pow_apply, hp]; rfl
    rcases sq_eq_one_iff.mp h with rfl|rfl <;> simp
  refine ⟨_, Lines.of_line e (FRep.dim_line χ) op.geometric wt, ?_, ?_⟩
  · intro τ
    rw [op.ht_eq, FRep.dim_line, Multiset.replicate_one]
  · intro v hv
    rw [FRep.char_line, he v hv]
    split <;> simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
