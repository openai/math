module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Token
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Contact
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Contact fee in a single station

This names the scalar used at both the actual end and the lagged
horizontal start. In the latter we use colors relative to the gauge.
No mask area here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData
open Supply Filter Topology

variable {Leg : Type} [Fintype Leg] (c : ClockData Leg)
variable (F : Face) (y : Col → c.Color) (w : c.Panel → ℝ) (j : ℝ) (x : Col → ℝ)

/-- Two-slot contact density, in relative colors. -/
def fee : ℝ :=
  c.contact w (c.signed (c.span (c.polar (fun a : F ↦ y a) (fun a ↦ x a)))) j

lemma fee_eq_ctRR :
    c.fee F y w j x = c.ctRR 0 w (c.polar (fun a : F ↦ y a) (fun a ↦ x a)) j := by
  simp [fee, ctRR]

lemma fee_shift (t : c.Color) (r : Leg → ℝ) :
    c.fee F (fun a ↦ c.shift r (y a)) (c.speed (c.shift r t)) j x =
      c.vol r ^ 2 * c.fee F y (c.speed t) j x := by
  rw [mul_comm, ← div_eq_iff (pow_ne_zero 2 (c.vol_pos r).ne')]
  rw [c.fee_eq_ctRR _ y]
  rw [show c.vol r = c.vol (0 + r) by rw [zero_add]]
  exact c.ctRR_add_shift 0 r j (fun _ => c.speed_shift ..) (fun _ => c.polar_shift ..)

variable {F y w j x}

lemma tendsto_fee {I : Type} {f : Filter I} {ys : I → Col → c.Color}
    {xs : I → Col → ℝ} (hw : ∀ i, w i ≠ 0)
    (hy : ∀ a ∈ F, Tendsto (fun i ↦ ys i a) f (𝓝 (y a)))
    (hx : ∀ a ∈ F, Tendsto (fun i ↦ xs i a) f (𝓝 (x a))) :
    Tendsto (fun i ↦ c.fee F (ys i) w j (xs i)) f (𝓝 (c.fee F y w j x)) := by
  simp only [fee_eq_ctRR]
  refine c.tendsto_ctRR tendsto_const_nhds tendsto_const_nhds ?_ tendsto_const_nhds hw
  refine tendsto_pi_nhds.mpr fun z ↦ ?_
  simp only [polar_apply]
  exact tendsto_finsetSum _ fun a _ ↦
    (hx a a.property).mul ((Real.continuous_exp.tendsto _).comp
      (tendsto_pi_nhds.mp (hy a a.property) z))

lemma fee_mono {G : Face} {z : Col → c.Color} (fg : F ⊆ G)
    (e : ∀ a ∈ F, y a = z a) (hx : ∀ a ∉ F, x a = 0) :
    c.fee F y w j x = c.fee G z w j x := by
  simp only [fee_eq_ctRR]
  congr 1
  funext i
  simp only [polar_apply]
  refine (F.sum_attach (fun a => x a * c.len (y a) i)).trans
    (Eq.trans ?_ (G.sum_attach (fun a => x a * c.len (z a) i)).symm)
  rw [← Finset.sum_subset fg (f := fun a => x a * c.len (z a) i)
    (by intro a _ ha; rw [hx a ha, zero_mul])]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [e a ha]

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
