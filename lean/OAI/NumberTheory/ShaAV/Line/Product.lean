module
public import OAI.NumberTheory.ShaAV.Line.Pull
public import OAI.NumberTheory.ShaAV.PV.ProdMap
public import OAI.NumberTheory.ShaAV.PV.Sub

public section

namespace SAV.PV

theorem prod_hyper (X Y : PV) :
    (X.prod Y).hyper =
      (X.prod Y).pull X Prod.fst X.hyper * (X.prod Y).pull Y Prod.snd Y.hyper :=
  Eq.symm ((X.prod Y).eq_hyper fun i =>
    Line.mul_mem
      (Line.comp_mem (X.var_mem_Γ (ofLex i).1) (X.reg_fst Y))
      (Line.comp_mem (Y.var_mem_Γ (ofLex i).2) (X.reg_snd Y)))

variable {X Y Z : PV}

theorem pull_prod_hyper {f : Z → X} {g : Z → Y} (hf : Z.Reg X f) (hg : Z.Reg Y g) :
    Z.pull (X.prod Y) (fun z => (f z, g z)) (X.prod Y).hyper =
      Z.pull X f X.hyper * Z.pull Y g Y.hyper := by
  rw [prod_hyper, map_mul, ← pull_comp (X.reg_fst Y) (hf.pair hg),
    ← pull_comp (X.reg_snd Y) (hf.pair hg)]
  rfl

@[simp] theorem pull_prod_hyper_left (X Y : PV) (y : Y) :
    X.pull (X.prod Y) (fun x => (x, y)) (X.prod Y).hyper = X.hyper := by
  simpa using pull_prod_hyper (Reg.id X) (Reg.const X Y y)

@[simp] theorem pull_prod_hyper_right (X Y : PV) (x : X) :
    Y.pull (X.prod Y) (fun y => (x, y)) (X.prod Y).hyper = Y.hyper := by
  simpa using pull_prod_hyper (Reg.const Y X x) (Reg.id Y)

theorem sub_hyper (X : PV) {s : Set X} (h : X.IsClosed s) :
    (X.sub h).hyper = (X.sub h).pull X Subtype.val X.hyper :=
  Eq.symm ((X.sub h).eq_hyper fun i => Line.comp_mem (X.var_mem_Γ i) (X.reg_val h))

theorem pull_sub_hyper {f : X → Y} (hf : X.Reg Y f)
    {s : Set Y} (h : Y.IsClosed s) (mem : ∀ x, f x ∈ s) :
    X.pull (Y.sub h) (fun x => ⟨f x, mem x⟩) (Y.sub h).hyper = X.pull Y f Y.hyper := by
  rw [sub_hyper, ← pull_comp (Y.reg_val h) (hf.subtype_mk h mem)]
  rfl

end SAV.PV
