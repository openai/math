/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Envelope
public import OAI.NumberTheory.RankCircuits.SQ.ND

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

open scoped HX.Sizes

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
variable [C.Compact]
variable {X Y : C.Obj} {X' Y' : HPrime → H.Obj} (a : W.Bundle X X') (b : W.Bundle Y Y')

theorem integrate_pressure (F : X.Flag) (c : G.R)
    {b : ℝˢ} (b0 : 0 ≤ b) (bm : G.Mod b)
    (D : X.Flag) (db : D.box b) :
    a.dg D + G.res b * a.vol
      + 2*c*(D.pair F + G.res b * F.tr) - c*(D.pair D - G.res b ^ 2 * X.dim) =
      lineInt (-b) b (fun u => a.pressure F c (2*c*G.windowRes b bm u) (D.cut u)) := by
  have : Legal X' := a.legal_hot
  have h := a.dg_window db (by trop)
  have j := Obj.Flag.Within.window db (by trop) F.moment (by simp)
  rw [Scale.res_neg,neg_mul,sub_neg_eq_add] at h j
  rw [F.moment_top] at j
  rw [h,db.second b0 bm,Flag.pair,j]
  layer u
  unfold pressure; split <;> ring

def prologue (F : X.Flag) (c : G.R) (b : G.R) :=
  b*(a.vol / X.volumeUnit) + 2*c*b*F.ntr + c*F.nnorm^2 + c*b^2*(X.dim / X.volumeUnit)

theorem integrate_npressure (F : X.Flag) (c : G.R)
    {b : ℝˢ} (b0 : 0 ≤ b) (bm : G.Mod b)
    (D : X.Flag) (db : D.box b) :
    a.prologue F c (G.res b) - (-a.dg D / X.volumeUnit + c*D.nd F ^ 2) =
      lineInt (-b) b (fun u => a.pressure F c (2*c*G.windowRes b bm u) (D.cut u))
        * X.volumeUnit⁻¹ := by
  rw [← a.integrate_pressure _ _ b0 bm D db,prologue,← F.npair_self,D.nd_sq_npair]
  simp only [Flag.npair_eq,Flag.ntr_eq]
  ring

variable {r : Roof G} {W' : Curve C H r}

/-- Transfer proximal upper bounds from `b` to `a` by pointwise comparison of
normalized pressures on subobjects. -/
theorem peak_transfer [W.Graded]
    (b : W'.Bundle Y Y')
    (gh : g < t.h)
    (F : X.Flag) (D : Y.Flag)
    (c : G.R) (c0 : 0 ≤ c) (cm : g.Mod c.val)
    (s : ℝˢ) (s0 : 0 ≤ s) (sm : g.Mod s)
    (dm : g.Mod X.dim.val) (im : g.Mod (X.volumeUnit⁻¹).val)
    (fit : F.Fits t.h)
    (fee : G.R)
    (comp : ∀ w : G.R, g.Mod w.val →
      b.peak D c w / Y.volumeUnit ≤ₐ[G.res g.v] a.peak F c w / X.volumeUnit + fee)
    (E : Y.Flag) (es : E.box s) :
    ∃ Z : X.Flag, Z.box s ∧
      -a.dg Z / X.volumeUnit + c*Z.nd F^2 ≤ₐ[G.res g.v]
        -b.dg E / Y.volumeUnit + c*E.nd D^2 +
          (a.prologue F c (G.res s) - b.prologue D c (G.res s)) + 2*G.res s * fee := by
  obtain ⟨Z,zs,z⟩ := a.pressure_flag g gh c c0 cm s s0 sm dm F fit
  refine ⟨Z,zs,?_⟩
  have : Legal X' := a.legal_hot
  have : Legal Y' := b.legal_hot
  have sg : G.Mod s := by trop
  suffices b.prologue D c (G.res s) - (-b.dg E / Y.volumeUnit + c*E.nd D ^ 2) ≤ₐ[G.res g.v]
      a.prologue F c (G.res s) - (-a.dg Z / X.volumeUnit + c*Z.nd F^2) + 2*G.res s*fee by trop only [this]
  have fee_eq : 2*G.res s*fee = lineInt (-s) s (fun _ => fee) := by
    rw [lineInt_const (by trop),Scale.res_neg]
    ring
  rw [b.integrate_npressure D c s0 sg E es,a.integrate_npressure F c s0 sg Z zs,fee_eq]
  layer u
  split
  swap; · exact .inl (by simp)
  rename_i h
  rw [Scale.windowRes_eq _ h.1.le h.2]
  refine .inr ⟨?_,by rtrop⟩
  have w : g.Mod (2*c*G.res u).val := by rtrop
  have e := mul_le_mul_of_nonneg_right (b.pressure_le D c (2*c*G.res u) (E.cut u))
      (inv_pos.mpr Y.volumeUnit_pos).le
  have p := comp _ w
  rw [div_eq_mul_inv,div_eq_mul_inv] at p
  have i : a.pressure F c (2*c*G.res u) (Z.cut u)*X.volumeUnit⁻¹ =ₐ[G.res g.v]
      a.peak F c (2*c*G.res u)*X.volumeUnit⁻¹ := by
    have e : (a.pressure F c (2*c*G.res u) (Z.cut u)-a.peak F c (2*c*G.res u))*X.volumeUnit⁻¹
        =ₐ[G.res g.v] (0 : G.R) := by rtrop only [im,gh,z u h.1 h.2]
    rw [sub_mul] at e
    trop only [e]
  trop only [i,e,p]

end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
