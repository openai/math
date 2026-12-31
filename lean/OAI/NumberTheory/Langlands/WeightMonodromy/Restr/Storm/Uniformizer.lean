module

public import OAI.NumberTheory.Langlands.FinPlace.Phase
public import OAI.NumberTheory.Langlands.Place.Map
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.FinPlace.RowSource
public import OAI.NumberTheory.Langlands.Uniformizer
import OAI.NumberTheory.Langlands.FinPlace.ContactTame
import OAI.NumberTheory.Langlands.Place.DecompEquiv
import OAI.NumberTheory.Langlands.Ram.PairGenerator

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

/-! ## Local contact of labels

MS07 wild-contact, contact formula via one uniformizer.
The local-field formula is `Ram.contact_unif`. Here we relate local
contact to global displacement (as in `PlacesContactSum`).
-/

private theorem one_aux (z : WithTop ℤ) (hz : 0 < z) : 1 ≤ z := by
  cases z with
  | top => exact le_top
  | coe n =>
    exact WithTop.coe_le_coe.mpr (Int.add_one_le_of_lt (WithTop.coe_lt_coe.mp hz))

private theorem unif_map
    {L M : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M] {π : L}
    (e : L ≃+* M) (he : ∀ x, ‖e x‖ = ‖x‖) (hπ : IsUnif π) : IsUnif (e π) := by
  have hl : ‖e π‖ < 1 := by rw [he]; exact hπ.norm_lt_one
  refine le_antisymm ?_ (one_aux _ (ord_pos.mpr hl))
  rw [← ord_uniformizer M]
  obtain ⟨x, hx⟩ := e.surjective (uniformizer M)
  rw [ord_le_ord, ← hx, he, he, ← ord_le_ord, hπ.ord_eq]
  exact one_aux _ (ord_pos.mpr (by rw [← he, hx]; exact norm_uniformizer_lt_one _))

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Place.CompAlgebra in
private theorem displacement_unif (g : Gal(K/ℚ)) (hg : g ∈ v.inertia ℚ)
    (F : v.Comp → v.Comp) (hc : Continuous F)
    (he : ∀ x, F (algebraMap K _ x) = algebraMap K _ (g x))
    {π : v.Comp} (hπ : IsUnif π) : ‖F π - π‖ = v.displacement g := by
  let q := v.restrict (algebraMap ℚ K)
  have : Fact (v.restrict (algebraMap ℚ K) = q) := ⟨rfl⟩
  let σ : Gal(v.Comp/q.Comp) :=
    Place.decompLift _ _ ⟨g, v.inertia_le_decomp ℚ hg⟩
  have hd (x) : σ (algebraMap K _ x) = algebraMap K _ (g x) :=
    Place.decompLift_algebraMap ..
  have hs := (Ram.isometry σ).continuous
  obtain ⟨⟨x, hx⟩, hm⟩ := v.displacement_max g hs hd
  change ‖σ x - x‖ = _ at hx
  have ht : Ram.contact σ = Ram.depth q.Comp (σ x - x) := by
    refine le_antisymm (Ram.contact_le_depth σ x) (Ram.le_contact_iff.mpr fun y => ?_)
    rw [Ram.depth_le_depth, hx]
    exact hm ⟨y, rfl⟩
  have hi : σ ∈ Ram.inertia q.Comp v.Comp := by
    rwa [← Ram.contact_pos_iff, ht, Ram.depth_pos, hx, v.displacement_lt_one]
  rw [v.toPlace.comp_ext hc hs (fun x => (he x).trans (hd x).symm), ← hx,
    ← Ram.depth_eq_depth (K := q.Comp), ← Ram.contact_unif hi hπ, ht]

variable [IsGalois ℚ K] (r : v.Row) (g h : Gal(K/ℚ))

theorem source_witness (hg : v.row g = r) :
    v.toPlace.restrict g.toRingHom = r.source.toPlace := by
  rw [← hg, FinPlace.source_row]
  rfl

/-- Contact is minus log distance of uniformizer images.
Same-place labels in one row as in a valid stack.
`FinPlace.source_row`: the common source place is pullback of v along g (or h).
For existence of π see `isUnif_uniformizer`. -/
theorem contact_uniformizer (hg : v.row g = r) (hh : v.row h = r) (hne : g ≠ h)
    {π : r.source.Comp} (hπ : IsUnif π) :
    let x := Place.map _ (source_witness v r g hg) π
    let y := Place.map _ (source_witness v r h hh) π
    x ≠ y ∧ v.phaseData.contact g h = -Real.log ‖x - y‖ := by
  intro x y
  have i := v.row_eq.mp (hg.trans hh.symm)
  have d := (v.toPlace.mem_decomp_iff _).mp (v.inertia_le_decomp ℚ i)
  have e : Place.map _ d y = x := by
    exact r.source.toPlace.comp_ext
      ((Place.continuous_map _ d).comp (Place.continuous_map _ (source_witness v r h hh)))
      (Place.continuous_map _ (source_witness v r g hg))
      (fun z => by simp [AlgEquiv.mul_apply]) π
  have u : IsUnif y :=
    unif_map (Place.congr h.toRingEquiv (source_witness v r h hh))
      (Place.norm_map _ (source_witness v r h hh)) hπ
  have a := displacement_unif v _ i _ (Place.continuous_map _ d) (Place.map_algebraMap _ d) u
  rw [e] at a
  rw [a]
  refine ⟨sub_ne_zero.mp (norm_pos_iff.mp ?_), rfl⟩
  rw [a]
  exact v.displacement_pos (mt mul_inv_eq_one.mp hne)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
