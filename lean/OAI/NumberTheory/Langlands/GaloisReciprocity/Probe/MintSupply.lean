module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Factory
public import OAI.NumberTheory.Langlands.Stock
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Mint
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire.WireBasic
import OAI.NumberTheory.Langlands.Reel.Well

/-!
# Printing supply
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open Set _root_.Filter Reel ProbeData
open scoped ComplexConjugate

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S}

private lemma coeff_alg (h : d.Basic) (p : Bool) (g : S) (i) :
    IsAlgebraic ℚ (d.coldCoeff p g i) ∧ IsAlgebraic ℚ (d.hotCoeff p g i) := by
  have sqrt (n : ℕ) : IsAlgebraic ℚ (Real.sqrt n : ℂ) := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
    exact mem_algebraicClosure_iff.mp (natCast_mem _ _)
  have w p i : IsAlgebraic ℚ (d.wave p g i) := by
    unfold wave
    have z : IsAlgebraic ℚ (Real.sqrt 2 : ℂ) := by simpa using sqrt 2
    rw [div_eq_mul_inv,div_eq_mul_inv]
    refine (IsAlgebraic.mul ?_ z.inv).mul (sqrt _).inv
    cases i with
    | inl a => exact h.alg_x g a
    | inr b =>
      simp only [Sum.elim_inr]
      split
      · exact h.alg_y g b
      exact (h.alg_y g b).neg
  have c i : IsAlgebraic ℚ (conj (d.wave (!p) g i)) :=
    (w _ i).algHom (starRingEnd ℂ).toRatAlgHom
  have t {z : d.I ⊕ d.J → ℂ} (a : ∀ i, IsAlgebraic ℚ (z i)) :
      IsAlgebraic ℚ (pivotScalar ι z) := by
    unfold pivotScalar
    split
    · exact (a _).inv
    · exact isAlgebraic_one
  exact ⟨(t (w p)).mul (w p i),(t c).mul (c i)⟩

private lemma capture (W : Water ι) {I : Type} [Finite I] (f : S → I → ℂ)
    (h : IsLocallyConstant f) (a : ∀ g i, IsAlgebraic ℚ (f g i)) :
    ∀ᶠ u in W.flow, ∀ g i (x : u.1.K), ι (u.2.loc x) = f g i → ‖x‖ ≤ 1 →
      Buffered u.1 x (f g i) := by
  have q : ∀ᶠ u in W.flow, ∀ z ∈ range f, ∀ i, ι.symm (z i) ∈ range u.2.num := by
    apply (eventually_all_finite h.range_finite).mpr
    rintro _ ⟨g,rfl⟩
    exact eventually_all.mpr fun i => W.num ((a g i).algHom ι.symm.toRingHom.toRatAlgHom)
  filter_upwards [q] with u h g i x e b
  have r := h _ (mem_range_self g) i
  rw [← e, RingEquiv.symm_apply_apply] at r
  obtain ⟨y,hy⟩ := u.2.bridge ⟨x,b⟩ r
  have j : u.1.ι y = x := congrArg Subtype.val hy
  exact ⟨y,j, by rw [Hub.active_apply, ← u.2.arch, j, e]⟩

private lemma wet (W : Water ι) (h : d.Basic) :
    ∀ᶠ u in W.flow, Wet d u := by
  filter_upwards [
    eventually_all.mpr (fun p => capture W _ (h.lc_coldCoeff p)
      (fun g i => (coeff_alg h p g i).1)),
    eventually_all.mpr (fun p => capture W _ (h.lc_hotCoeff p)
      (fun g i => (coeff_alg h p g i).2))]
    with u a b w v p g i
  exact ⟨a p g i _ (v.col ..) ((norm_le_pi_norm _ _).trans (v.norm_α h p g).le),
    b p g i _ (v.row ..) ((norm_le_pi_norm _ _).trans (v.norm_β h p g).le)⟩

theorem factory {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    (s : Stock K) : PrintFactory K :=
  print_factory s fun h => (water _).elim fun W => ⟨W, wet W h⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
