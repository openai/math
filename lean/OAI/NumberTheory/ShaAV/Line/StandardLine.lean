module
public import OAI.NumberTheory.ShaAV.Line.Standard
public import OAI.NumberTheory.ShaAV.Line.Product
public import OAI.NumberTheory.ShaAV.AV.Group

@[expose] public section
noncomputable section

namespace SAV.AV
open PV

variable (X : AV)

/-- Line of multiplication-law scalars. -/
def normerLine (n : ℤ) : X.Line :=
  X.hyper ^ (n.natAbs ^ 2) / X.pull X (n • ·) X.hyper

/-- Line of addition-law scalars. -/
def paraLine : (X.prod X).Line :=
  (X.prod X).hyper ^ 2 /
    ((X.prod X).pull X (fun p => p.1 + p.2) X.hyper *
     (X.prod X).pull X (fun p => p.1 - p.2) X.hyper)

theorem paraLine_eq : X.paraLine =
    (X.prod X).hyper ^ 2 /
      (X.prod X).pull (X.prod X) (fun p => (p.1 + p.2, p.1 - p.2)) (X.prod X).hyper := by
  rw [paraLine, pull_prod_hyper X.reg_add X.reg_sub]

theorem pull_normerLine {S : PV} {f : S → X} (hf : S.Reg X f) (n : ℤ) :
    S.pull X f (X.normerLine n) =
      S.pull X f X.hyper ^ (n.natAbs ^ 2) / S.pull X (n • f) X.hyper := by
  rw [normerLine, map_div, map_pow, ← pull_comp (X.reg_zsmul n) hf]
  rfl

theorem pull_paraLine {S : PV} {f g : S → X} (hf : S.Reg X f) (hg : S.Reg X g) :
    S.pull (X.prod X) (fun x => (f x, g x)) X.paraLine =
      (S.pull X f X.hyper ^ 2 * S.pull X g X.hyper ^ 2) /
        (S.pull X (f + g) X.hyper * S.pull X (f - g) X.hyper) := by
  rw [paraLine, map_div, map_pow, pull_prod_hyper hf hg, mul_pow, map_mul,
    ← pull_comp X.reg_add (hf.pair hg), ← pull_comp X.reg_sub (hf.pair hg)]
  rfl

variable [X.Standard]

theorem normer_unit (n : ℤ) : (X.normerLine n).Unit (X.normer n) :=
  ⟨Presents.mem_Γ (fun i => X.normer_mem n i) (X.reg_zsmul n), X.normer_ne_zero n⟩

theorem para_unit : X.paraLine.Unit (fun p => X.para p.1 p.2) := by
  rw [paraLine_eq]
  refine ⟨Presents.mem_Γ ?_ (X.reg_add.pair X.reg_sub),
    fun p => X.para_ne_zero p.1 p.2⟩
  intro i
  change (fun p : X.prod X =>
    X.para p.1 p.2 *
      (X.coord (p.1 + p.2) (ofLex i).1 * X.coord (p.1 - p.2) (ofLex i).2)) ∈ _
  simpa only [mul_assoc] using X.para_mem (ofLex i).1 (ofLex i).2

theorem symmetric : X.cls (X.pull X Neg.neg X.hyper) = X.cls X.hyper := by
  have h := (X.normer_unit (-1)).cls_eq_one
  rw [normerLine, map_div, div_eq_one] at h
  simpa using h.symm

end SAV.AV
