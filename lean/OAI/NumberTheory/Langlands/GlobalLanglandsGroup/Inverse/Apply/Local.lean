module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Apply
public import OAI.NumberTheory.Langlands.RecAPI
public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI
public import OAI.NumberTheory.Langlands.SphericalClassification
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.BZ.TemperedTheory
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.NumberTheory.Langlands.BZBridge
import OAI.NumberTheory.Langlands.LocalChar.Finite

/-!
# Local building blocks for surjectivity
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Apply

open BZ

variable [Satake.Classify]

section Finite

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private lemma letter (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ l : Letter K, l.root = z ∧ l.Unramified ∧ l.exp = 0 := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  let l := Letter.ofChar <| LocalChar.unram K (Units.mk0 z hn)
  have er : l.root = z := by
    rw [Letter.root, Letter.toIrr_ofChar, Irr.central_ofChar, LocalChar.unram_uniformizer]
    rfl
  have hu : l.Unramified :=
    ⟨rfl, by rw [Letter.toIrr_ofChar, Irr.central_ofChar]; simp⟩
  refine ⟨l, er, hu, neg_eq_zero.mp ?_⟩
  have h : (1 : ℝ) < resCard K := by exact_mod_cast one_lt_resCard K
  apply (Real.strictMono_rpow_of_base_gt_one h).injective
  dsimp only
  rw [Real.rpow_zero, ← (Satake.Classify.results K).norm_root hu, er, hz]

private lemma letters (A : Multiset ℂ) (hu : ∀ z ∈ A, ‖z‖ = 1) :
    ∃ s : Multiset (Letter K), s.map Letter.root = A ∧ ∀ l ∈ s, l.Unramified ∧ l.exp = 0 := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @cons z A ih =>
    obtain ⟨l, hl, hl'⟩ := letter K z (hu z (by simp))
    obtain ⟨s, he, hs⟩ := ih (fun a ha ↦ hu a (by simp [ha]))
    refine ⟨l ::ₘ s, by rw [Multiset.map_cons, he, hl], fun a ha ↦ ?_⟩
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · exact hl'
    · exact hs a ha

theorem exists_of_roots [Classification K] [TemperedTheory K] {n : ℕ} (A : Multiset ℂ)
    (hu : ∀ z ∈ A, ‖z‖ = 1) (hd : A.card = n) :
    ∃ π : HilbDual (MGL n K), π.Tempered ∧ π.Spherical ∧ π.satake = A := by
  obtain ⟨s, e, hs⟩ := letters K A hu
  let x := Irr.ofBlocks (s.map Letter.toSeg)
  have es : x.support = s := by rw [Irr.support_ofBlocks, expand_map_toSeg]
  have ht : x.Tempered := by
    rw [Irr.tempered_ofBlocks_iff]
    intro b hb
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp hb
    exact (hs l hl).2
  have hsph : x.Spherical := by
    apply (Satake.Classify.results K).spherical
    · rw [es]
      exact fun l hl ↦ (hs l hl).1
    · rw [Irr.blocks_ofBlocks]
      intro b hb
      obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hb
      rfl
  have he : x.satake = A := by rw [Irr.satake, es, e]
  have hr : x.rank = n := by rw [← hsph.data.card, he, hd]
  have un : x.rep.Unitarizable :=
    TemperedTheory.tempered_unitary x.irred (by rwa [Irr.ofRep_rep])
  obtain ⟨π, eπ⟩ := x.exists_toIrr hr un x.admissible
  have hp : π.Spherical := by rwa [← π.spherical_toIrr, eπ]
  exact ⟨π, by rwa [HilbDual.tempered_nonarch, eπ], hp, by rw [← hp.satake_toIrr, eπ, he]⟩

end Finite

open FiniteRS

theorem local_data (F : Type) [Field F] [NumberField F]
    [ArchGL.Correspondence] [AllClassification] [AllTemperedTheory] [PairTheory] :
    Local F where
  infinite v P hu hd := by
    obtain ⟨π, he⟩ := (ArchGL.Correspondence.existsUnique P hu hd).exists
    obtain ⟨hp, he⟩ := (ArchGL.Correspondence.archRec_iff π P).mp he
    exact ⟨π, by rwa [HilbDual.tempered_arch], he⟩
  finite v A hu hd := exists_of_roots v.Comp A hu hd
  roots v π τ _ hs _ := by
    rw [PairSpherical.roots (π.spherical_toIrr.mpr hs), hs.satake_toIrr]
  conductor v π π' τ _ _ hs hs' _ := by
    rw [PairSpherical.conductor (π.spherical_toIrr.mpr hs),
      PairSpherical.conductor (π'.spherical_toIrr.mpr hs')]
    rfl

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Apply
