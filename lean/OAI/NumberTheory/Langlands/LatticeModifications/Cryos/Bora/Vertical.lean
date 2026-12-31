module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Squall

/-!
# For compact budgets check one shape
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cryos

open Emission Supply PIT DG Lab Pair Illum

set_option autoImplicit false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {f : Starlight} {c : Seal.Mode} {A : f.S.Request}
  {F G : Face} {i : (f.S.theme I).Pad U} {j : TFun N f.H}
  {χ : (f.bare U F i.data c).C → ℂ} {h : I → (f.bare U F i.data c).C → ℂ}

lemma Bora.squall [Price.InitialAPI] (b : Bora f c A F G i j χ h)
    {d} (v : (f.bare U F i.data c).venue.P.Bench d)
    {w} (hw : w ∈ F.cone.tube)
    {n : ℕ} {r : ℝ} (hr : 0 < r)
    (m : ∀ t : ℝ, 1 ≤ t →
      Budgeted (f.bare U F i.data c).venue.P χ h (t • w) (r / t ^ n)) :
    Squall f c A F G i j χ h n := by
  -- scalar envelope of costs at each object
  let P := (f.bare U F i.data c).venue.P
  let val X (a : Option I) := a.elim ‖χ X‖ fun i ↦ ‖h i X‖
  let φ X := ⨆ a : Option I, val X a
  have le (X) (t : ℝ) (ht : 1 ≤ t) (a) :
      val X a ≤ (r / t ^ n) * (P.price (t • w)).mass X := by
    cases a
    · exact (m t ht).cap X
    · exact (m t ht).hi _ X
  have lo (X a) : val X a ≤ φ X :=
    le_ciSup (Set.forall_mem_range.mpr (le X 1 le_rfl) |> Exists.intro _) _
  have tt : Thrift P n φ := by
    refine thrift_of_dyadic v (isCompact_singleton (x := w)) hr ?_
    refine .of_forall fun k ↦ ⟨w, rfl, ?_, fun X ↦ ?_⟩
    · rw [mem_tube, map_smul]; exact (mem_tube.mp hw).smul (by positivity)
    · rw [abs_of_nonneg (show 0 ≤ φ X from (norm_nonneg _).trans (lo X none))]
      exact ciSup_le (le X _ (one_le_pow₀ (by norm_num)))
  refine ⟨b, fun K hc hk ↦ ?_⟩
  obtain ⟨L, hL, s⟩ := tt K hc hk
  exact ⟨_, hL, fun z hz t ht ↦
    ⟨fun X ↦ (lo X none).trans ((le_abs_self _).trans (s z hz t ht X)),
     fun a X ↦ (lo X (some a)).trans ((le_abs_self _).trans (s z hz t ht X))⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cryos
