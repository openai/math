module

import Mathlib.Topology.Algebra.Group.ClosedSubgroup

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Airbase
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Project
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.CoinvAPI
public import OAI.NumberTheory.Langlands.FRep.LocBasic
public import OAI.NumberTheory.Langlands.FRep.LocalBasic
public import OAI.NumberTheory.Langlands.WD.Endpoints

/-!
# Coinvariants are presented by tiny inertia
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio

set_option autoImplicit false


open Away

section

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)} {v : FinPlace F}
  [LocalWDData] [PeriodRings] [LocalWDTheory] [LocalWDCoinvAPI]

theorem tiny_presents (hx : X.IsContinuous) (hd : 0 < X.dim)
    (hv : v.p.val ≠ p) (w : LocalWeil v.Comp) :
    0 < (X.wd v).coinv.dim ∧ ∃ H₀ : OpenSubgroup (AbsGal v.Comp), ∀ H ≤ H₀,
      Presents X (tiny H) (signal w) ((X.wd v).coinv.ρ w) := by
  have hc := hx.loc v
  have hp : (resChar v.Comp).val ≠ p := by rwa [v.resChar_comp]
  have hg := (FRep.localGeometric_iff_of_ne hp).mpr hc
  constructor
  · apply Nat.pos_of_ne_zero
    rw [Ne, WD.dim_coinv_eq_zero, FRep.wd, LocalWDAt.localWD_dim hg]
    exact hd.ne'
  obtain ⟨π,sur,act,H₀,ker⟩ := hc.exists_surjective_localWD_coinv hp
  refine ⟨H₀, fun H h ↦ ⟨π,sur, (ker H h).trans ?_, act w⟩⟩
  apply congrArg (Submodule.span _)
  ext
  constructor
  · rintro ⟨g,hg,ig,x,e⟩
    exact ⟨_,⟨g,⟨hg,ig⟩,rfl⟩,x,e⟩
  · rintro ⟨_,⟨g,⟨hg,ig⟩,rfl⟩,x,e⟩
    exact ⟨g,hg,ig,x,e⟩

end

theorem smaller {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (A B : OpenSubgroup G) :
    ∃ C : OpenSubgroup G, C.toSubgroup.Normal ∧ C ≤ A ∧ C ≤ B := by
  let H := A ⊓ B
  have : H.toSubgroup.FiniteIndex := H.finiteIndex_of_finite_quotient
  let C : OpenSubgroup G := ⟨H.toSubgroup.normalCore,
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed H.isClosed)⟩
  have : C ≤ H := H.normalCore_le
  exact ⟨C, inferInstanceAs H.toSubgroup.normalCore.Normal, le_inf_iff.mp this⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio
