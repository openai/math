module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-! # Live tails reached by an entering stencil -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Lab

variable {ι σ : Type} {s : Stencil σ ι}

theorem Lab.Stencil.label_high [Finite σ] {L}
    (e : s.route.Enters (orthant σ) L) (w : ι → ℝ) :
    ∀ᶠ t in atTop, L.Pos (qr (s.label t) - w) := by
  have a : ic (1 : σ → ℝ) ∈ (orthant σ).tube := by
    simp [mem_tube,orthant_pos]
  have b := e.maps a
  rw [mem_tube,im_route,im_ic] at b
  obtain ⟨r,h⟩ := (L.ray_eventually_above b (w - qr s.origin)).exists
  obtain ⟨q,g⟩ := exists_rat_gt r
  filter_upwards [eventually_ge_atTop (fun _ : σ => q)] with t ht
  have d : (orthant σ).NN (qr t - r • 1) := by
    rw [orthant_nn]
    intro i
    rw [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact sub_nonneg.mpr (g.le.trans (Rat.cast_le.mpr (ht i)))
  have j := h.add_nn (e.nn d)
  simp only [route_vec,map_sub,map_smul] at j
  convert j using 1
  simp [label]
  abel

open Probe

variable [Fintype σ] {d : σ → ℕ}

theorem Test.Pencil.tendsto_high {S : Test ι} (P : S.Pencil d s)
    (e : s.route.Enters (orthant σ) S.cone) :
    Tendsto P.f.obj (probeHigh d) S.high := by
  intro _ h
  obtain ⟨v,p⟩ := h
  exact (s.label_high e v).mono fun t a => p _ ((P.label t).symm ▸ a)

theorem Studio.Correct.high {U : Studio ι} {b} (c : U.Correct b)
    (P : U.test.Pencil d s)
    (e : s.route.Enters (orthant σ) U.test.cone) :
    U.High P :=
  fun i => (P.tendsto_high e) (c.tail i)

namespace PIT.Playbill.Stocked

variable {I D : Type} [AddCommGroup D] {M : Machine I}
  {B : Playbill M D ι} {b : ℕ}

theorem high (a : B.Stocked b) (P : B.test.Pencil d s)
    (e : s.route.Enters (orthant σ) B.edict.head.cone) :
    B.studio.High P :=
  fun i => (P.tendsto_high e) (a.toSetup.tail a.basic.heading i)

theorem production (a : B.Stocked b) (P : B.test.Pencil d s)
    (e : s.route.Enters (orthant σ) B.edict.head.cone)
    {L} (c : s.Covers L) :
    B.Production L b := by
  refine ⟨a,?_,_,inferInstance,_,_,P,c,a.high P e⟩
  intro z hz
  obtain ⟨_,h,rfl⟩ := c hz
  exact e.maps h

end PIT.Playbill.Stocked
end OAI.NumberTheory.Langlands.LatticeModifications
