module

public import OAI.NumberTheory.Langlands.Format
public import OAI.NumberTheory.Langlands.IsCharge
public import OAI.NumberTheory.Langlands.LengthRanked
import all OAI.NumberTheory.Langlands.LatticeModifications.Pair.Outgoing
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AI.AIRank

/-!
# Approximate overlap of positive subobjects controls charge

P4 §101. Melt bridge in the collar account. Given two positives with grid-monic maps to a common
positive, know how much it costs to join their images at box observation.
We need to compare charges of the two positives. If one positive embeds
in the other making the mono triangle commute, the small cone does this.
But in general no containment either way is needed. Nor do we need a
positive implementing the intersection or the union.

Use the derived square (fiber of X → cone(Y → Z)). Its two outgoing arms
permit taking the *same* price cut of the square as a go-between.
`error` estimates one arm: its observation rank loss controls the
charge difference. This is exactly the cost argument in
`Pair.Outgoing`, with zero tail (`X` positive). We need its internal
estimate since we choose which square fiber and cut, not an existential
factorization, so also reuse a short piece of the wrapper there. The
sum of losses is the symmetric-difference cost in the conclusion.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen.Projects

open _root_.CategoryTheory
open scoped Ac

variable {s : Format} {C : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
  {R : Screen s C E} {P : Price C} {ψ : C → ℝ} {tax : ℝ}

private theorem cost {D X B : C} {f : D ⟶ X} {g : X ⟶ B}
    (h : R.Projects P) (t : C.tri f g) (hb : R.Pos B) :
    (len E).rk ((R.view s.box).onTri g) =
      len E ((R.view s.box).sample X) - len E ((R.view s.box).sample D) := by
  have co := h.cohom s.box
  have mono := co.monic t (pos_iff_zero.mp hb _ _ (by decide))
  exact eq_sub_of_add_eq' ((len E).rk_monic mono ▸ (len E).rk_add (co t))

private theorem error {U D V X B : C} (h : R.Projects P)
    (hψ : IsCharge ψ) (ht : 0 ≤ tax) (bound : ∀ W, |ψ W| ≤ tax * P.mass W)
    (hu : P.High (-1/4) U) (hv : P.Low (-1/4) V) (cut : C.ext U D V)
    (t : C.ext D X B) (hx : R.Pos X) (hb : R.Pos B) :
    |ψ X - ψ U| ≤ tax * (len E ((R.view s.box).sample X) -
                          len E ((R.view s.box).sample D)) := by
  obtain ⟨f, g, t⟩ := t
  obtain ⟨u, v, cut⟩ := cut
  obtain ⟨W, w, tw⟩ := C.cone (u ≫ f)
  rw [← cost h t hb, hψ tw.ext, add_sub_cancel_left]
  refine (bound W).trans (mul_le_mul_of_nonneg_left ?_ ht)
  obtain ⟨F, sound⟩ := h.exists_sound
  have tq := F.exact tw
  rw [Functor.map_comp] at tq
  have δ := projection_bound (N := 0) sound.model (F.exact t) (F.exact cut) tq
    (sound.above (P.high_ge hu) (by norm_num))
    (F.price.low_mono (sound.below hv) (by norm_num))
    (F.price.low_mono (sound.below (h.phases hb).2) (by norm_num))
    (fun j hj => (pos_iff_zero.mp hx _ j (by omega)).of_iso (F.obsCompare _ _ _).symm)
  rw [Finset.range_zero, Finset.sum_empty, add_zero] at δ
  calc
    _ ≤ 16 * F.price.mass (F.proj.obj W) := by linarith [sound.mass' W, P.mass_nonneg W]
    _ ≤ _ := δ
    _ = _ := ((F.compare _).rk_eq (C.packMor g)).symm

private theorem twin {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : R.Projects P) (hx : R.grid.Mono (C.packMor f)) (hy : R.grid.Mono (C.packMor g))
    (hψ : IsCharge ψ) (ht : 0 ≤ tax) (bound : ∀ W, |ψ W| ≤ tax * P.mass W) :
    let r := R.view s.box
    |ψ X - ψ Y| ≤ tax * (
      2 * (len E).sb ((r.onTri f).range ⊔ (r.onTri g).range) -
      len E (r.sample X) - len E (r.sample Y)) := by
  intro r
  obtain ⟨B, k, tg⟩ := C.cone g
  obtain ⟨D, _, t⟩ := C.fiber (f ≫ k)
  obtain ⟨A₀, _, tf⟩ := C.fiber f
  obtain ⟨_, tf'⟩ := tf.rot (C.shift_one _)
  have t' := (tf.coct_ext tg t).rot (C.shift_one _)
  have co : R.Cohom := h.cohom
  have ha := co.cone tf' hx
  have hb := co.cone tg hy
  obtain ⟨U, V, hu, hv, cut⟩ := P.exists_cut (-1/4) D
  apply (abs_sub_le _ (ψ U) _).trans
  rw [abs_sub_comm (ψ U)]
  apply (add_le_add
    (error h hψ ht bound hu hv cut t.ext hx.source hb)
    (error h hψ ht bound hu hv cut t' hy.source ha)).trans_eq
  rw [← mul_add]
  apply congrArg (tax * ·)
  have mx : (len E).rk (r.onTri f) = len E (r.sample X) := (len E).rk_monic (hx.monic _)
  have my : (len E).rk (r.onTri g) = len E (r.sample Y) := (len E).rk_monic (hy.monic _)
  have ker : (r.onTri g).range = (r.onTri k).ker := (co _ tg).range
  have e := (len E).rk_seq_add (r.onTri f) (r.onTri k)
  rw [mx, ← ker, ← AF.onTri_comp, cost h t hb] at e
  have m := (len E).modular (r.onTri f).range (r.onTri g).range
  rw [← Length.rk, ← Length.rk, mx, my] at m
  linarith

/-- Charge difference for two grid monos to Z, bounded by cost of non-overlap. -/
public theorem mono_close {X Y Z : C.ac} {f : Mor X Z} {g : Mor Y Z}
    (h : R.Projects P) (hx : R.grid.Mono f) (hy : R.grid.Mono g)
    (hψ : IsCharge ψ) (ht : 0 ≤ tax) (bound : ∀ W, |ψ W| ≤ tax * P.mass W) :
    |ψ (C.unpack X) - ψ (C.unpack Y)| ≤ tax * (
      2 * rk (((R.view s.box).map f).range ⊔ ((R.view s.box).map g).range) -
      len E (R.view s.box X) - len E (R.view s.box Y)) :=
  twin (X := C.unpack X) (Y := C.unpack Y) (Z := C.unpack Z) (f := f) (g := g)
    h hx hy hψ ht bound

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen.Projects
