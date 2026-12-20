module
public import OAI.NumberTheory.RankCircuits.Grid.Real
public import OAI.NumberTheory.RankCircuits.NSA.Scale

/-!
# Matrix magnitude tools

In particular `open OAI.NumberTheory.RankCircuits.NSA.MatTrop` for matrix magnitude
trop triggers (opt-in).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Growth
open Matrix

namespace MatTrop

attribute [scoped trop_trigger hfrob] hfrob_nonneg hfrob_zero hfrob_neg hfrob_htrans
  hfrob_add hfrob_mul hfrob_smul hfrob_one

attribute [scoped trop_trigger hvnorm] hvnorm_nonneg hvnorm_zero hvnorm_neg
  hvnorm_add hvnorm_smul hvnorm_hmvec hvnorm_hrow hvnorm_hcol hvnorm_hsingle

attribute [scoped trop_trigger hdot] abs_hdot_le
attribute [scoped trop_trigger HMatrix.entry] entry_le_hfrob

variable {I J : Obj} [HIdx I] [HIdx J]

@[scoped trop_trigger hfrob]
theorem hfrob_onegl : hfrob (hm (1 : HGL I ℝ)) = hsqrt (hcard I) := by
  rw [hm_one,hfrob_one]

@[scoped trop_trigger hfrob]
theorem hfrob_mulgl (g k : HGL I ℝ) :
    hfrob (hm (g*k)) ≤ hfrob (hm g) * hfrob (hm k) := by
  rw [hm_mul]; exact hfrob_mul ..

@[scoped trop_trigger hfrob]
theorem hfrob_sub (A B : HMatrix I J ℝ) :
    hfrob (A-B) ≤ hfrob A + hfrob B := by
  rw [sub_eq_add_neg]
  exact (hfrob_add ..).trans_eq (by rw [hfrob_neg])

@[scoped trop_trigger hvnorm]
theorem hvnorm_sub (x y : I ⟶ᵢ ℝˢ) : hvnorm (x-y) ≤ hvnorm x + hvnorm y := by
  rw [sub_eq_add_neg]
  exact (hvnorm_add ..).trans_eq (by rw [hvnorm_neg])

end MatTrop

open MatTrop

variable {I : Obj} [HIdx I]

/-- On a moderate-dimensional space, the subgroup of linear maps
of jointly moderate size (map and inverse). -/
@[trop_unfold] def Mild (G : Scale) (g : HGL I ℝ) : Prop :=
  G.Mod (hfrob (hm g)) ∧ G.Mod (hfrob (hm g⁻¹))

variable {G : Scale} {g k : HGL I ℝ}

theorem mild_one (h : G.Mod (hcard I)) : Mild G (1 : HGL I ℝ) := by
  unfold Mild
  rw [inv_one]; trop

theorem Mild.inv (h : Mild G g) : Mild G (g⁻¹) :=
  ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem Mild.mul (h : Mild G g) (h' : Mild G k) : Mild G (g*k) := by
  unfold Mild
  rw [_root_.mul_inv_rev]
  trop

/-- Frobenius agreement. -/
@[trop_unfold] def HardNear (G : Scale) (g k : HGL I ℝ) : Prop :=
  G.Tiny (hfrob (hm g - hm k))

theorem HardNear.refl (g : HGL I ℝ) : HardNear G g g := by
  unfold HardNear; rw [sub_self]; trop

theorem HardNear.symm (h : HardNear G g k) : HardNear G k g := by
  unfold HardNear; rw [← neg_sub, hfrob_neg]; exact h

theorem HardNear.trans {l : HGL I ℝ} (h : HardNear G g k) (h' : HardNear G k l) :
    HardNear G g l := by
  unfold HardNear
  rw [← sub_add_sub_cancel _ (hm k) _]; trop

theorem HardNear.mul {g' k' : HGL I ℝ} (h : HardNear G g k) (h' : HardNear G g' k')
    (hg' : Mild G g') (hk : Mild G k) :
    HardNear G (g*g') (k*k') := by
  unfold HardNear
  rw [hm_mul, hm_mul, ← sub_add_sub_cancel _ (hm k * hm g') _, ← sub_mul, ← mul_sub]
  trop

theorem HardNear.inv (h : HardNear G g k) (hg : Mild G g) (hk : Mild G k) :
    HardNear G g⁻¹ k⁻¹ := by
  have hh := ((HardNear.refl g⁻¹).mul h hg hg.inv).mul
    (HardNear.refl k⁻¹) hk.inv (hg.inv.mul hk)
  rw [inv_mul_cancel,one_mul,mul_assoc,mul_inv_cancel,mul_one] at hh
  exact hh.symm

variable {J : Obj} [HIdx J]

private theorem peak_entry (A : HMatrix I J ℝ) :
    ∃ b : ℝˢ, (0 ≤ b) ∧ (∀ i j, |A i j| ≤ b) ∧
      (b = 0 ∨ ∃ i j, b = |A i j|) := by
  have fi : HFinite I := inferInstance
  have fj : HFinite J := inferInstance
  standardize with fi fj
  rcases isEmpty_or_nonempty I with h | h
  · exact ⟨0,le_rfl,fun i => isEmptyElim i, Or.inl rfl⟩
  rcases isEmpty_or_nonempty J with h | h
  · exact ⟨0,le_rfl,fun _ j => isEmptyElim j, Or.inl rfl⟩
  obtain ⟨⟨i,j⟩,mx⟩ := Finite.exists_max (fun p : I × J => |A p.1 p.2|)
  exact ⟨|A i j|, abs_nonneg _, fun i' j' => mx (i',j'), Or.inr ⟨i,j,rfl⟩⟩

theorem hfrob_mod {A : HMatrix I J ℝ} (hi : G.Mod (hcard I)) (hj : G.Mod (hcard J))
    (h : ∀ i j, G.Mod (A i j)) : G.Mod (hfrob A) := by
  obtain ⟨b,hb,mx,e⟩ := peak_entry A
  have mod : G.Mod b := by
    rcases e with rfl | ⟨i,j,rfl⟩
    · trop
    · trop [h i j]
  trop [hfrob_bound A hb mx]

theorem hfrob_tiny {A : HMatrix I J ℝ} (hi : G.Mod (hcard I)) (hj : G.Mod (hcard J))
    (h : ∀ i j, G.Tiny (A i j)) : G.Tiny (hfrob A) := by
  obtain ⟨b,hb,mx,e⟩ := peak_entry A
  have mod : G.Tiny b := by
    rcases e with rfl | ⟨i,j,rfl⟩
    · trop
    · trop [h i j]
  trop [hfrob_bound A hb mx]

end OAI.NumberTheory.RankCircuits.NSA
