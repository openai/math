module

public import OAI.NumberTheory.Langlands.LatticeModifications.Agrees
public import OAI.NumberTheory.Langlands.LatticeModifications.SizeStable

/-!
# Propagating the integral lattice across a gauge perturbation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coset

open _root_.OAI.NumberTheory.Langlands.Witt

variable {p n : ℕ} [Fact p.Prime] {E K : Type}
  [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

lemma near_match {X : Coset n E A R} {x y : Gauge n E M}
    {b d : ℝ} (hd : 0 ≤ d)
    (h : toMer X = mk B x) (hx : x.Pole b) (hy : x.Agrees y (d+b)) :
    ∃ Y, toMer Y = mk B y ∧ Close (Tags.depth p K d) X Y := by
  obtain ⟨z,rfl⟩ := mk_surjective X
  obtain ⟨g,hg⟩ := mk_eq_mk.mp h.symm
  let u := Gauge.map MF.ofWB g
  change x * u = Gauge.map MF.of z at hg
  have hp : u.Pole b := by
    simpa [←hg] using hx.inv.mul (Gauge.pole_mf_of z)
  have he := hy.mul_right hp
  rw [hg,add_sub_cancel_right] at he
  obtain ⟨z',hz⟩ := (Gauge.mf_pole_zero_iff _).mp
    (he.pole (Gauge.pole_mf_of _) (neg_nonpos.mpr hd))
  refine ⟨mk _ z', ?_, close_mk_of_congr ?_⟩
  · rw [toMer_mk,hz]
    exact mk_mul_map ..
  · rwa [Gauge.congr_depth_iff_mer,hz]

end OAI.NumberTheory.Langlands.LatticeModifications.Coset
