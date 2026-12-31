module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon.Instrument

/-! Ribbon of full section mass. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


open Filter Topology

lemma torsion : IsAddTorsion DeckMod := by
  intro x
  obtain ⟨p,rfl⟩ := red_surjective x
  obtain ⟨n, hn, y, hy⟩ := GaussRat.clear p
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  exact ⟨n, hn, by rw [← map_nsmul, red_eq_zero, nsmul_eq_mul]; exact ⟨y,hy⟩⟩

namespace Ribbon

variable {C : Ac.{0}} [Abel C] [Measured C] [Space C] {X : C}
variable [Phases] [Division] [TorsionData]

structure Full (R : Ribbon X) (c : ℝ) : Prop extends Law R where
  high : ∀ᶠ d : ℤ in atTop, ∀ u, (R.tape d u).mass = d * len C X + c

namespace Full

variable [LengthComplete C] [TorsionLaws] [UnaryLaws]
variable {R : Ribbon X} {c : ℝ} (h : R.Full c)
include h

lemma good : R.inst.Good := by
  obtain ⟨d, hd⟩ := eventually_atTop.mp h.high
  refine h.toLaw.good (c := min c (-(d * len C X))) (fun e => ?_)
  rcases le_total d e with le|le
  · rw [hd _ le]
    gcongr
    exact min_le_left ..
  · apply le_trans _ (Tape.mass_nonneg _)
    have he : (e:ℝ) * len C X ≤ d * len C X :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le) ((len C).nonneg _)
    linarith [min_le_right c (-(d * len C X))]

variable [Random.API]

lemma law : R.inst.Law := Random.API.law torsion h.good

lemma lim (U : Sb X) :
    Tendsto (fun d : ℤ => ((R.cloud d 0 (fun _ => U)).mass - d * rk U : ℝ) |> (↑· : ℝ → EReal))
      atTop (𝓝 (R.deg U)) :=
  (h.law.degree_tendsto U).comp (f := fun d => (d,0)) (by rw [tendsto_comap_iff]; exact tendsto_id)

lemma top : R.deg ⊤ = c := by
  refine tendsto_nhds_unique (h.lim ⊤) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h.high] with d hd
  change (c:EReal) = ↑(R.inst.mass (d,0) ⊤ - d * rk (⊤ : Sb X))
  simp [hd]

end Full
end Ribbon

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
