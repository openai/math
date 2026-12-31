module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Course
public import OAI.NumberTheory.Langlands.AG.ECy.Cap
public import OAI.NumberTheory.Langlands.AG.ECy.Top

/-!
Course cap twists
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable {X Y Z U V : Space k} {f : Y ⟶ X}

namespace Course
variable [CycleAPI k] [ChartChow k] [ChartDimAPI k] [ECyAPI k] [ChartNormalization k]
variable {α : Op f} {d n m : ℤ} (c : Course α d)
variable (hx : Charted X) (hd : DimLE X n) (e : m = n+d)
include c hx hd e

lemma cap_coeff {y : Y.Pt} (dy : HasDim y m) :
    ∃ r : ℚ, 0 < r ∧ ∀ z : ECy X n,
      ECy.coeff y (ECy.cap α m z) = r * ECy.coeff (ptMap f y) z := by
  obtain ⟨U,u,p,v,rfl⟩ := eq_atlas (f:=f) hx y
  let g := pb.snd f u
  let s := pb.isPullback f u
  have b := p.base c.rep s
  have := b.good
  have := p.good
  have hy := c.charted hx
  have hy' := (c.dim hx e).mpr hd
  have dw := c.top_maps hx hd e dy
  rw [← ptMap_comp,s.w,ptMap_comp] at dw ⊢
  have hv := (b.hasDim hy v).mp dy
  have hw : HasDim (ptMap g v) n := (p.hasDim hx _).mp dw
  obtain ⟨a,ha,A⟩ := ECy.coeff_eval hx hd p _ hw
  obtain ⟨b',hb,B⟩ := ECy.coeff_eval hy hy' b _ hv
  obtain ⟨q,hq,Q⟩ := (c.wet s p.domain).drip v (by rw [hv.iDim_eq, hw.iDim_eq, e])
  refine ⟨_,div_pos (mul_pos ha hq) hb, fun z => ?_⟩
  obtain ⟨r,hr,R⟩ := Cy.classMap_surj (ECy.eval_grade u z)
  have wa : α.HasDegree (n-m) := by rw [show n-m = -d by omega]; exact c.degree
  have L : Cy.classMap _ (Cy.cut (α.base s) r) =
      ECy.eval (pb.fst f u) (ECy.cap α m z) := by
    rw [ECy.eval_cap hx hy c.rep hy' wa p s,Cy.classMap_cut,R,Op.base_eval]
  have M := Cy.cut_graded (wa.base s) hr
  rw [show n-(n-m) = m by omega] at M
  rw [div_mul_eq_mul_div,eq_div_iff hb.ne',mul_comm,← B, ← L,
    topCoeff_class b.domain (b.dimLE hy hy') _ hv M,Q r hr]
  change r (ptMap g v) * q = a * q * ECy.coeff (ptMap u (ptMap g v)) z
  rw [← topCoeff_class p.domain (p.dimLE hx hd) _ hw hr,R,A]
  ring

lemma cap_effective (z : ECy X n) (hz : z.Effective) : (ECy.cap α m z).Effective := by
  intro y dy
  obtain ⟨_,a,b⟩ := c.cap_coeff hx hd e dy
  rw [b]
  exact mul_nonneg a.le (hz _ (c.top_maps hx hd e dy))

lemma cap_bij : Function.Bijective (ECy.cap α m (n:=n)) := by
  have hy := c.charted hx
  have hy' := (c.dim hx e).mpr hd
  constructor
  · intro z z' h
    refine ECy.ext_coeff hx hd fun x dx => ?_
    obtain ⟨y,rfl,dy⟩ := c.top_lift hx x
    rw [dx.iDim_eq, ← e] at dy
    obtain ⟨_,a,b⟩ := c.cap_coeff hx hd e ((hy'.hasDim_iff ..).mpr dy)
    exact mul_left_cancel₀ a.ne' (by rw [← b, ← b, h])
  · intro w
    let back : X.Pt → Y.Pt := fun x => (c.top_lift hx x).choose
    classical
    obtain ⟨z,hz⟩ := ECy.exists_coeff hx hd fun x =>
      if h : HasDim (back x) m then ECy.coeff (back x) w / (c.cap_coeff hx hd e h).choose else 0
    refine ⟨z,ECy.ext_coeff hy hy' fun y dy => ?_⟩
    have dx := c.top_maps hx hd e dy
    obtain ⟨ey,de⟩ := (c.top_lift hx (ptMap f y)).choose_spec
    change iDim (back _) = _ at de
    rw [dx.iDim_eq,← e] at de
    specialize hz _ dx
    rw [show back (ptMap f y) = y from c.top_inj hx hy' ((hy'.hasDim_iff ..).mpr de) dy ey,
      dite_eq_left dy] at hz

    obtain ⟨a,b⟩ := (c.cap_coeff hx hd e dy).choose_spec
    rw [b,hz,mul_div_cancel₀ _ a.ne']

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Course
