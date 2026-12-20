/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

/-! Uniform residue average notation for Activation and beyond. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v

variable {g : Scale} {I : Obj.{u}} [HFinite I] [Nonempty I]

/-- Residue uniform average. -/
abbrev ravg (f : I → g.R) : g.R := rexpect (HDist.unif I) f

@[legal] theorem legal_ravg :
    Legal (fun (I : Obj.{u}) [Testable I] => @ravg g I) := by unfold ravg; legal

variable [Testable I] {f h : I → g.R}

@[simp] theorem ravg_const (a : g.R) : ravg (fun _ : I => a) = a :=
  rexpect_const ..

theorem ravg_add (lf : Legal f) (lh : Legal h) :
    ravg (fun i => f i + h i) = ravg f + ravg h :=
  reval_add _ lf lh

theorem ravg_sub (lf : Legal f) (lh : Legal h) :
    ravg (fun i => f i - h i) = ravg f - ravg h :=
  reval_sub _ lf lh

theorem ravg_mul (a : g.R) (lf : Legal f) :
    ravg (fun i => a * f i) = a * ravg f :=
  reval_mul _ _ lf

theorem ravg_mono (lf : Legal f) (lh : Legal h) (p : ∀ i, f i ≤ h i) :
    ravg f ≤ ravg h :=
  reval_mono _ lf lh p


theorem ravg_lt [g.Small I] (lf : Legal f) (lh : Legal h) (p : ∀ i, f i ≤ h i)
    (e : ∃ i, f i < h i) :
    ravg f < ravg h := by
  rw [ravg,ravg,rexpect_unif lf,rexpect_unif lh]
  have fin : HFinite I := inferInstance
  have ne : Nonempty I := inferInstance
  have b : 1 ≤ (hcard I : ℝˢ) := by
    standardize with fin ne
    exact_mod_cast Nat.card_pos (α:=I)
  refine div_lt_div_of_pos_right (Scale.sum_lt lf lh p e) ?_
  rtrop [g.small_mod I]

variable {J : Obj.{v}} [HFinite J] [Nonempty J] [Testable J]

private theorem sameProb {ι : Type*} {p q : FProb ι} (h : ∀ f, p.eval f = q.eval f) : p = q := by
  cases p; cases q; congr; exact FMeasure.ext (funext h)

theorem ravg_reindex (k : I → J) (lk : Legal k) (bij : Function.Bijective k)
    {f : J → g.R} (lf : Legal f) :
    ravg (fun i => f (k i)) = ravg f := by
  unfold ravg
  rw [← rexpect_map _ lk lf]
  congr 1
  obtain ⟨k,rfl⟩ := lk.internal
  unfold Function.Bijective Function.Injective Function.Surjective at bij
  standardize with bij

  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let e := Equiv.ofBijective k bij
  refine sameProb fun f => ?_
  simp only [FProb.map,FMeasure.eval_map,FProb.eval_uniform,Finset.card_univ]
  rw [Fintype.card_congr e]
  congr 1
  exact e.sum_comp f

theorem ravg_prod [Nonempty (I ×ᵢ J)] [Testable (I ×ᵢ J)]
    {f : (I ×ᵢ J) → g.R} (lf : Legal f) :
    ravg f = ravg fun i => ravg fun j => f (ipair i j) := by
  unfold ravg
  rw [← rexpect_prod _ _ lf]
  congr 1
  standardize
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  refine sameProb fun f => ?_
  simp only [FProb.prod,FMeasure.eval_prod,FProb.eval_uniform]

  have p : Fintype.ofFinite (I × J) = (inferInstance : Fintype (I × J)) := Subsingleton.elim _ _
  rw [p]
  simp [Fintype.sum_prod_type, div_eq_mul_inv, ← Finset.sum_mul]
  ring

end OAI.NumberTheory.RankCircuits.NSA
