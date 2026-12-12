module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Mass
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Paired
import OAI.NumberTheory.Transcendence.Geo.Proj.CommonAffine
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Fiber

/-! # Large charts inside the integral-points domain

`Model.choose_domain` uses property AF on the model and the noetherian
topology on the special fiber. -/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Transcendence.Exponential.Peak.Model

open Dagger

variable {p : ℕ} [Fact p.Prime]
  {G : AGp (Sp qbar)} {ρ : qbar →+* ℂ_[p]} (m : Model G ρ)

local notation "inc" => algebraMap 𝓞_ℂ_[p] ℂ_[p]

lemma mem_iff_norm (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (x := x)).symm

lemma domain_subset (r : AChart m.π) :
    unitDomain ρ (r.pullback m.pb) ⊆ m.tube := by
  rintro x ⟨hx, h⟩
  let z := m.incl.pt x.val
  have hz : z.support ∈ r.U := by
    rw [Scheme.pt.support_pt]
    exact hx
  rw [r.pullback_ev] at h
  let a (i : r.I) : 𝓞_ℂ_[p] := ⟨r.ev z i, (mem_iff_norm _).mpr (h i)⟩
  obtain ⟨y, hy, he⟩ := r.lift inc Subtype.val_injective m.localMap a z
    { mem := fun _ => (z.specializes_support _).mem_open r.U.isOpen hz
      base := by
        unfold z
        rw [m.agrees, ← Scheme.pt.pt_comp, m.pb.w, Scheme.pt.pt_comp, x.property,
          Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt]
      reads := fun i => z.reads_of_reg (r.reg i _ hz) }
  exact ⟨y, by rw [← hy.base, Sp.pt_toRingHom], he⟩
lemma mem_domain (r : AChart m.π) (x : G.pt (Sp.pt ρ))
    (y : m.X.pt 𝓞_ℂ_[p]) (he : y.map inc = m.incl.pt x.val)
    (hy : y.support ∈ r.U) :
    x ∈ unitDomain ρ (r.pullback m.pb) := by
  constructor
  · change m.incl x.val.support ∈ r.U
    rw [← Scheme.pt.support_pt, ← he]
    exact (y.specializes_support_map inc).mem_open r.U.isOpen hy
  · rw [r.pullback_ev, ← he]
    intro i
    erw [r.ev_map_of_mem hy, ← mem_iff_norm]
    exact (r.ev y i).property

private lemma fiber_noetherian {X Y : Scheme} (f : X ⟶ Y) [LocallyOfFiniteType f]
    [QuasiCompact f] (y : Y) : NoetherianSpace (f ⁻¹' {y}) := by
  rw [← noetherianSpace_iff_of_homeomorph (f.fiberHomeo y)]
  have : IsNoetherian (f.fiber y) := by unfold Scheme.Hom.fiber; exact .mk
  infer_instance

theorem choose_domain {μ : Set (G.pt (Sp.pt ρ)) → ℝ} (hm : Mass μ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r, unitDomain ρ r ⊆ m.tube ∧ μ (m.tube \ unitDomain ρ r) < ε := by
  classical
  have := m.qp
  have := IsQuasiProjective.locallyOfFiniteType m.π
  have : QuasiCompact m.π := IsQuasiProjective.quasiCompact
  let S := m.π ⁻¹' {(Sp.pt m.localMap).support}
  have : NoetherianSpace S := fiber_noetherian ..
  choose y hy heq using fun x : m.tube =>
    show ∃ _, _ from x.property
  let z (x : m.tube) : S := ⟨(y x).support,
    show m.π (y x).support = _ by rw [← Scheme.pt.support_pt, hy]⟩
  let o (r : AChart m.π) : Set S := Subtype.val ⁻¹' r.U
  have hp (l : Finset S) : ∃ r, ↑l ⊆ o r := by
    obtain ⟨U, ha, hu⟩ := IsQuasiProjective.commonAffine m.π (l.image Subtype.val)
    obtain ⟨r, rfl⟩ := AChart.exists_chart m.π ha
    exact ⟨r, fun _ hx => hu (Finset.mem_image_of_mem _ hx)⟩
  obtain ⟨r, hr⟩ := ((hm.restrict m.tube).map z).choose_open o
    (fun r => r.U.isOpen.preimage continuous_subtype_val) hp he
  refine ⟨_, m.domain_subset r, lt_of_le_of_lt (hm.mono ?_) hr⟩
  rintro x ⟨hx, hx'⟩
  exact ⟨⟨x, hx⟩, fun h => hx' (m.mem_domain r x _ (heq ⟨x, hx⟩) h), rfl⟩

end OAI.NumberTheory.Transcendence.Exponential.Peak.Model
