module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.View
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Grid

/-!
# Peak strip filter and zoom schedule

The convergence involves two parameters: the final depth T and,
inside that, the tiny mask a. Always local to an outer mask Ω.
Use offsets from q*T where q approaches j from below.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane

open Filter Topology

variable {A : Type*} [GeneralizedBooleanAlgebra A] (μ : A → ℝ) (Ω : A)

/-- Scan at arbitrarily large depths; for each, on tiny masks
of positive area in Ω. -/
def scan : Filter (ℕ × A) :=
  atTop.curry (Mask.lit μ (Mask.bits Ω))

theorem scan_iff {p : ℕ × A → Prop} :
    (∀ᶠ z in scan μ Ω, p z) ↔
      ∀ᶠ T in atTop, ∀ᶠ a in Mask.lit μ (Mask.bits Ω), p (T,a) :=
  eventually_curry_iff

theorem scan_fst : Tendsto Prod.fst (scan μ Ω) atTop :=
  fun _ he => (scan_iff μ Ω).mpr ((show ∀ᶠ _ in atTop, _ from he).mono fun _ h => Eventually.of_forall fun _ => h)

theorem scan_pos : ∀ᶠ z in scan μ Ω, 0 < μ z.2 :=
  (scan_iff μ Ω).mpr (Eventually.of_forall fun _ => Mask.lit_pos)

/-- Schedule. Leaving increasing but sublinear room on the right. -/
structure Zoom (j : ℝ) (g : ℕ → Grid) : Prop where
  root : ∀ᶠ n in atTop, (g n).j = j
  ap (x : ℝ) : ∀ᶠ n in atTop, (g n).aperture x ≤ (g n).j
  depth : Tendsto (fun n => (g n).T) atTop atTop
  aim : Tendsto (fun n => (g n).q) atTop (𝓝 j)
  mesh : Tendsto (fun n => (g n).d * (g n).T) atTop (𝓝 0)

instance : Nonempty Grid :=
  ⟨⟨1,1,0,0,1,one_pos,one_pos,by simp,one_pos⟩⟩

theorem Grid.exists_fit {j q T : ℝ} (ht : 0 < T) (hq : 0 < q) (hj : q < j) :
    ∃ g : Grid, g.j = j ∧ g.q = q ∧ g.T = T ∧ g.d*T ≤ 1/T := by
  obtain ⟨n,hn⟩ := exists_nat_gt (q*T*T)
  have hn' := (mul_pos (mul_pos hq ht) ht).trans hn
  refine ⟨⟨T,j,q,n,q/n,ht,div_pos hq hn',?_,hj⟩, rfl,rfl,rfl,?_⟩
  · rw [mul_div_cancel₀ _ hn'.ne']
  change q/n*T ≤ _
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hn' ht,one_mul]
  exact hn.le

end OAI.NumberTheory.Langlands.LatticeModifications.Pane
