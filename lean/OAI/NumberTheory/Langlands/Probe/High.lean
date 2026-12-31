module

public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.DG.SwapDiag
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Cube.Excision
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.DG.TwHull

/-!
# Propagation from high corners of a probe ray
-/

public section
namespace OAI.NumberTheory.Langlands.Probe

open DG _root_.CategoryTheory

variable {d : Unit → ℕ}


private lemma botLevel (x : Unit → ℚ) (h : ℚ) : Koszul.level d x () h ⊥ = x := by
  simp [Koszul.level, Koszul.weight]

private lemma highLevel (x : Unit → ℚ) {h : ℚ} (hh : 0 ≤ h) {s} (hs : s ≠ ⊥) :
    x () + h ≤ Koszul.level d x () h s () := by
  obtain ⟨i,hi⟩ : ∃ i, s i = true := by
    by_contra! k
    exact hs (funext fun i => Bool.eq_false_iff.mpr (k i))
  simp only [Koszul.level, Pi.add_apply, axis_here, add_le_add_iff_left]
  have lo j : 0 ≤ Koszul.weight d () h s j := by unfold Koszul.weight; split <;> simp [hh]
  simpa [Koszul.weight,hi] using
    Finset.single_le_sum (fun j _ => lo j) (Finset.mem_univ i)


/-- Any stable predicate holding at the high probe widths and on Koszul
totals holds at every vertex. One wide cube suffices at each low width:
remove its initial vertex and everything else is high. -/
theorem of_high_ray {P : (shape ℚ d).Obj → Prop}
    (hp : (cpx (Line ℚ d)).triCat.Stable P)
    (tot : ∀ x {h} (hh : 0 ≤ h), P (ks d x () hh))
    (c : ℚ) (high : ∀ x, c ≤ x () → P (corner d x)) :
    ∀ w, P w := by
  have cor x : P (corner d x) := by
    let h := max 0 (c - x ())
    have hh : 0 ≤ h := le_max_left ..
    obtain ⟨B, cells, _, k, hk⟩ := Cube.excision (koszul d x () hh)
    have hk' : P k.obj := hk ▸ (((tw.shift _ _).stable_iff hp).mpr (tot x hh))
    have hB : P B := by
      refine tw.stable_of_terms hp B (fun i => ?_)
      obtain ⟨s, hs, he⟩ := cells i
      change P (cpx.single _ (B.cell i))
      rw [he, koszul_obj]
      exact high _ ((sub_le_iff_le_add'.mp (le_max_right ..)).trans (highLevel x hh hs))
    simpa only [koszul_obj,botLevel] using hp.left ⟨_,_,k.tri⟩ hB hk'
  exact fun w => tw.stable_of_terms hp w (fun _ => cor _)


theorem eval_of_high_ray {R A : DGCat.{0}} [Stable A]
    {P : Enh R A → Prop} (hp : (R ⇉ A).triCat.Stable P)
    (F : Enh R (cat ℚ d A)) (c : ℚ)
    (h : ∀ x, c ≤ x () → P ((vert A (corner d x)).enh.comp F)) (i : (shape ℚ d).Obj) :
    P ((vert A i).enh.comp F) := by
  let G : Diag (shape ℚ d) (R ⇉ A) := (swapDiag R.bar _ A).obj F
  have eq (v : (shape ℚ d).Obj) : (vert A v).enh.comp F = G.ob v := by
    rw [Strict.enh_comp]
    exact congrArg (fun f => Strict.obj f F) (vert_swap _ _ _ v).symm
  simp only [eq] at h ⊢
  refine of_high_ray (P := fun v => P (G.ob v)) ?_ (fun _ _ _ => hp.via_zero (kills G ..)) c h i
  exact hp.comap ((spec ℚ d).under G).exact

end OAI.NumberTheory.Langlands.Probe
