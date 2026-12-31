module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.TraceAdds
public import OAI.NumberTheory.Langlands.SceneGenerate
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Propagating marking support across cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open CategoryTheory Limits DG Collapse Lab

variable {C : DGCat.{0}} [Stable C]

/-- Burned at every strictly positive marking distance. -/
def Burn (m : ℚ≥0 → Mark C) (X : C.Obj) := ∀ q, 0 < q → (m q).arrow X = 0

namespace Burn

variable {m : ℚ≥0 → Mark C} {X Y Z : C.Obj}

theorem susp (t : C.triCat.susp X Y) : Burn m X ↔ Burn m Y :=
  forall_congr' fun q => forall_congr' fun _ => (m q).zero_susp t

variable (a : Mark.Adds m)
include a

theorem mid (t : C.triCat.ext X Y Z) (x : Burn m X) (z : Burn m Z) : Burn m Y := by
  obtain ⟨f,g,t⟩ := t
  intro q h
  have p := half_pos h
  obtain ⟨k,e⟩ := t.desc (show f ≫ (m (q/2)).arrow Y = 0 by
    rw [Mark.naturality, x _ p, zero_comp])
  obtain ⟨j,r⟩ := a (q/2) (q/2) Y
  rw [← add_halves q, ← cancel_mono j.hom, zero_comp, r, ← e,
    Category.assoc, Mark.naturality, z _ p, zero_comp, comp_zero]

theorem stable : C.triCat.Stable (Burn m) where
  zero _ _ := (isZero_zero _).eq_of_src _ _
  mid t := mid a t
  left {_ _ Z} t y z :=
    let ⟨_,s⟩ := C.triCat.exists_loop Z
    mid a (t.rot' s) ((susp s).mpr z) y
  right {X _ _} t x y :=
    let ⟨_,s⟩ := C.triCat.exists_susp X
    mid a (t.rot s) y ((susp s).mp x)

omit [Stable C] in
private theorem up {r q} (h : r ≤ q) (b : (m r).arrow X = 0) : (m q).arrow X = 0 := by
  obtain ⟨s,rfl⟩ := exists_add_of_le h
  obtain ⟨i,e⟩ := a r s X
  rw [← cancel_mono i.hom, e, b, zero_comp, zero_comp]

private theorem retain {P : Price C.triCat} {p} (t : C.triCat.ext X Y Z)
    (x : P.High p X) (y : Burn m Y)
    {r q} (pos : 0 < r) (h : r ≤ q) (z : P.Low (p+1) ((m r).obj Z)) :
    (m q).arrow X = 0 := by
  obtain ⟨f,g,t⟩ := t
  apply up a h
  apply P.lift_ext ((m r).exact t) z x
  rw [← Mark.naturality, y r pos, comp_zero, zero_comp]

theorem cut [Price.InitialAPI] {κ : Type} {M : Lab κ} {V : M.Chart C.triCat} {d}
    (b : V.Bench d) {v : κ → ℝ}
    (tr : ∀ q, (m q).Translates V ((q : ℝ) • v))
    {z} (hz : z ∈ M.tube) : (V.price z).CutClosed (Burn m) := by
  intro p X Y Z t x l y q hq
  obtain ⟨s,hs,f⟩ := (mem_tube.mp hz).exists_fits v
  have qp : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨r',h',u'⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (q : ℝ) (1/(4*d*s+1)) by positivity)
  let r : ℚ≥0 := ⟨r', by exact_mod_cast h'.le⟩
  have hr : (0 : ℝ) < r := h'
  have u : (r : ℝ) < min _ _ := u'
  obtain ⟨rq,k⟩ := lt_min_iff.mp u
  have g : M.Fits ((r : ℝ) • v) (((r : ℝ)*s) • im z) := by
    rw [mul_smul]
    exact f.smul hr.le
  apply retain a t x y (r := r)
  · exact_mod_cast hr
  · exact_mod_cast rq.le
  apply (V.price z).low_mono (((tr r).strict b hz (mul_pos hr hs) g).low l)
  linarith [(lt_div_iff₀ (by positivity : (0:ℝ) < 4*d*s+1)).mp k]

end Burn

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
