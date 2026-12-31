module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Brim

/-!
# Price inequalities on shallow offers

Disjointness on readings. Comparing a sloped price with the reservoir,
using mildness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Watermark
open MulOpposite Shape
variable {F : FieldOver R.toGround} {C : Scene S F} {D : Setting R}

abbrev Separate (b c : Basin D S) : Prop :=
  b.y.Apart c.y ∨ b.y = c.y ∧ Disjoint b.U c.U

lemma stain {b : Basin D S} (h : b.Valid)
    {x : C.Strings} {i} (hx : b.stoneHeight x i ≠ 0) :
    ∃ j : R.JAll, op j • i ∈ D.plaques.extend b.U ∧ berth (j⁻¹ • x) = b.y := by
  obtain ⟨_,hu,lt⟩ := exists_between ((h.stoneHeight_nonneg ..).lt_of_ne hx.symm)
  obtain ⟨j,m,g⟩ := h.hitStone hu.le lt
  exact ⟨j,m,(same_berth (scaleNative h.native hu) g).trans (berth_radio ..)⟩

lemma split {b c : Basin D S} (h : b.Valid) (k : c.Valid)
    (s : Separate b c) (x : C.Strings) (i) :
    b.stoneHeight x i = 0 ∨ c.stoneHeight x i = 0 := by
  by_contra! n
  obtain ⟨j,m,e⟩ := stain h n.1
  obtain ⟨l,q,f⟩ := stain k n.2
  have g : b.y.traj (l⁻¹ * j) = c.y := by rw [← e,← berth_smul,mul_smul,smul_inv_smul,f]
  rcases s with a|⟨eq,d⟩
  · exact a _ g
  have u : op (l⁻¹ * j) • (op l • i) ∈ D.plaques.extend b.U := by
    rwa [← mul_smul,← op_mul,mul_inv_cancel_left]
  obtain ⟨z,hz,qz⟩ := window_overlap k.large h.large q u
  have stab : l⁻¹ * j ∈ b.y.stab := (b.y.mem_stab _).mpr (g.trans eq.symm)
  exact Set.disjoint_left.mp d ((h.fixed _ stab).subset qz) hz

lemma saturated {b : Basin D S} (h : b.Valid) {j : R.JAll} (hj : j ∈ b.y.stab)
    {i} (m : op j • i ∈ D.plaques.extend b.U) : i ∈ D.plaques.extend b.U := by
  let E := (op j • ·) ⁻¹' (D.plaques.extend b.U)
  have oe : IsClopen E := (D.plaques.clopen_extend h.large).preimage
    (continuous_const_smul _)
  have ex : D.plaques.diagram ⁻¹' E = b.U := by
    rw [← h.fixed j hj]
    ext z
    simp only [E,Set.mem_preimage,← Plaques.diagram_smul]
    rw [← Set.mem_preimage,D.plaques.diagram_preimage_extend h.large]
  rw [← ex,D.plaques.extend_preimage_diagram oe]
  exact m

abbrev Spots (S : Shape R) := (i : R.I) × (S.profile i).BoxIdx

lemma water_ready (y : S.Coast) :
    (shallow (A.reservoirBasin y) F).Ready :=
  shallow_ready (div_pos A.positive (by norm_num)) (.const one_pos)

lemma reservoir_nonneg (y : S.Coast) (x : C.Strings) (i) :
    0 ≤ (A.reservoirBasin y).stoneHeight x i :=
  ((water_ready y).bounds x i).1

lemma sloped [Nonempty (Spots S)] {b : Basin A.D S}
    (h : b.Valid) (m : b.Mild (A.depth / 4))
    {f r} (hr : 0 < r) (bd : ∀ i j, f ≤ r * b.w i j)
    (x : C.Strings) (i) :
    f * b.stoneHeight x i ≤ r * (A.reservoirBasin b.y).stoneHeight x i := by
  obtain ⟨z,hz⟩ := Finite.exists_min (fun j : Spots S => b.w j.1 j.2)
  let w := b.w z.1 z.2
  have hw : 0 < w := (h.native _).pos _
  have budget : b.cap * w ≤ A.depth / 4 := m _ _
  suffices b.stoneHeight x i ≤ (A.reservoirBasin b.y).stoneHeight x i / w by
    refine (mul_le_mul_of_nonneg_right (bd z.1 z.2) (h.stoneHeight_nonneg ..)).trans ?_
    rw [mul_assoc,mul_le_mul_iff_right₀ hr]
    exact (le_div_iff₀' hw).mp this
  by_contra! lt
  obtain ⟨u,lo,hi⟩ := exists_between lt
  obtain ⟨j,_,p⟩ := h.hitStone ((div_nonneg (reservoir_nonneg ..) hw.le).trans lo.le) hi
  refine ((div_lt_iff₀ hw).mp lo).not_ge ((water_ready _).le_price ?_ ⟨j,?_,p.mono ?_⟩)
  · exact (mul_le_mul_of_nonneg_right (hi.le.trans (h.stoneHeight_le ..)) hw.le).trans budget
  · change _ ∈ A.D.plaques.extend Set.univ
    rw [full_window]
    trivial
  intro i' j'
  change u * w * 1 ≤ _
  have pos := (div_nonneg (reservoir_nonneg ..) hw.le).trans lo.le
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (hz ⟨i',j'⟩) pos

lemma sum_sloped [Nonempty (Spots S)]
    {I : Type*} [Fintype I] {b : I → Basin A.D S} {y}
    (h : ∀ k, (b k).Valid) (m : ∀ k, (b k).Mild (A.depth / 4))
    (s : Pairwise fun k l => Separate (b k) (b l))
    (ye : ∀ k, (b k).y = y) {f : I → ℝ} {r} (hr : 0 < r)
    (bd : ∀ k i j, f k ≤ r * (b k).w i j)
    (x : C.Strings) (i) :
    ∑ k, f k * (b k).stoneHeight x i ≤ r * (A.reservoirBasin y).stoneHeight x i := by
  by_cases e : ∃ k, (b k).stoneHeight x i ≠ 0
  · obtain ⟨k,n⟩ := e
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (fun l _ lk => by
      rw [(split (h l) (h k) (s lk) x i).resolve_right n,mul_zero]),← ye k]
    exact sloped (h _) (m _) hr (bd k) ..
  push Not at e
  rw [Finset.sum_eq_zero (fun k _ => by rw [e,mul_zero])]
  exact mul_nonneg hr.le (reservoir_nonneg ..)
end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
