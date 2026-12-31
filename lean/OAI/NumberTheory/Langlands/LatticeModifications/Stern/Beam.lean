module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Dock
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Detection along a forward stencil

Coverage of the target tube isn't required for detection, if every
probe position goes to that tube: price the source only at those
positions and apply coverage criterion in the orthant.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe Filter Oriel

theorem vivid_forward {σ : Type} [Fintype σ] [PricingAPI] [PrismLaw]
    {d : σ → ℕ} {C : DGCat.{0}} [Stable C] {M : Metal}
    {ι : Type} {L : Lab ι} {s : Stencil σ ι} {p r} {j : Light C M d}
    (h : Light.Shines j L s p r) (m : M.Good)
    (e : Set.MapsTo s.route (orthant σ).tube L.tube) :
    Vivid j := by
  let t : Stencil σ σ := ⟨0,Euler.axis⟩
  have mt : t.mat = LinearMap.id := Euler.linearMap_ext fun _ => t.mat_axis _
  have rt (z) : t.route z = z := by
    have o : t.origin = 0 := rfl
    simp [Stencil.route, o, mt, Route.ofRat_id]
  have l : Light.Shines j (orthant σ) t (p ∘ s.route) r := by
    intro z hz _
    rw [rt]
    exact h hz (e hz)
  exact vivid l m (fun z hz => ⟨_,hz,rt z⟩)

/-! ### One-dimensional stencil -/

variable {ι : Type} (o v : ι → ℚ)

def beam (o v : ι → ℚ) : Stencil Unit ι := ⟨o, fun _ => v⟩

theorem beam_label (x) : (beam o v).label x = o + x () • v := by
  rw [Stencil.label, ← Euler.map_axis_expansion, Fintype.sum_unique, Stencil.mat_axis]; rfl

theorem beam_maps [Finite ι] (hv : ∀ i, 0 < v i) :
    Set.MapsTo (beam o v).route (orthant Unit).tube (orthant ι).tube := by
  intro z hz
  rw [mem_tube, Stencil.im_route, ← Euler.map_axis_expansion, Fintype.sum_unique,
    rx_axis, Stencil.mat_axis]
  apply (orthant ι).smul (hz default)
  intro i
  change 0 < (v i : ℝ)
  exact_mod_cast hv i

theorem beam_eval :
    Tendsto (fun x : Unit → ℚ => x ()) atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop (fun _ : Unit => b)).mono fun _ h => h ()

theorem beam_grows [Finite ι] (hv : ∀ i, 0 < v i) :
    Tendsto (beam o v).label atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have : ∀ᶠ t in atTop, ∀ i, (b i - o i) / v i ≤ t :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [beam_eval.eventually this] with x hx
  rw [beam_label]
  exact fun i => sub_le_iff_le_add'.mp ((div_le_iff₀ (hv i)).mp (hx i))

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
