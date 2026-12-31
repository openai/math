module

public import OAI.NumberTheory.Langlands.ED.Code.Grid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sample.SampleWeight

/-!
# Fitted Bundle tape formula
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED ED.Torsion ED.Code
open scoped Ac Space Matrix

open Sample Hull Spindle

namespace Marker

variable {C : Ac.{0}} [Abel C] [Space C] {X : C}
variable [Division] [TorsionData] [Phases] [UnaryLaws] {n : Type}
variable {A : Curves n X} {W : Range n} {F : Frames n X} {p : n → ℤ} {d : ℤ}

lemma Fits.column_mem (f : Fits W A F) (h : High W A) (hp : p ≠ 0) (hw : W p d) (u x) :
    (fun s => column (F p) d u s x) ∈ A p d u := by
  have hf i := f.mem hp hw (weight_code (h.pos hp hw) u i)
    (bipro.proj (fun _ => X) i x)
  have sum := Finset.sum_induction _
    (fun v => v ∈ A p d u) (fun _ _ => Tape.add_mem _) (Tape.zero_mem _)
    (s := Finset.univ) (fun i _ => hf i)
  convert sum using 1
  funext s
  simp [Finset.sum_apply,column,bipro.desc_apply]

variable [TorsionLaws]

lemma Fits.mem_iff (f : Fits W A F) (h : High W A) (hp : p ≠ 0) (hw : W p d) (u) {g} :
    g ∈ A p d u ↔ ∃ x, ∀ s, column (F p) d u s x = g s := by
  constructor
  · intro hg
    obtain ⟨x,hx⟩ := (anchor_bijective (f.iso hp) d u).2 (fun i => g (anchor d i))
    exact ⟨x,congrFun (Perfect.ext (h.perfect hp hw u)
      (by simp [(h.pos hp hw).le]) (anchor_inj d) (f.column_mem h hp hw u x) hg
      (congrFun hx))⟩
  · rintro ⟨x,e⟩
    rw [← funext e]
    exact f.column_mem h hp hw u x

lemma Fits.sample [Fintype n] {b : Bundle n X} (f : Fits W A b.F) (h : High W A)
    {J : Type} [Fintype J] (q : Query n J) (hp : q.p ≠ 0) (hw : W q.p (q.actual b.T)) (y) :
    y ∈ b.scanner J q ↔ ∃ g ∈ A q.p (q.actual b.T) (b.twistAt q),
      ∀ j, (Col.copies J X).proj j y = b.V (along q.p q.a (q.pt j)) (g (q.pt j)) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,f.column_mem h hp hw _ x,(b.proj_map q · x)⟩
  · rintro ⟨g,hg,e⟩
    obtain ⟨x,hx⟩ := (f.mem_iff h hp hw _).1 hg
    exact ⟨x, pack_ext (Col.copies J X) (fun j => by rw [b.proj_map,hx,e])⟩

open Filter

/-- Recover the orbit from tape membership. -/
lemma Fits.recover (f : Fits W A F) (h : High W A) (hp : p ≠ 0) (hw : W p d)
    (y : P → El X)
    (hy : ∀ u, ∀ g ∈ code (d-1) u, (fun s => g s • y s) ∈ A p d u)
    (s) : F p s (y 0) = y s := by
  have hd := h.pos hp hw
  let I := Fin (d-1).toNat
  obtain ⟨t,ht,hs⟩ : ∃ t : I → P, Function.Injective (red ∘ t) ∧
      ∀ i, red (t i) ≠ red 0 ∧ red (t i) ≠ red s := by
    cases isEmpty_or_nonempty I
    · exact ⟨0,fun {i} => isEmptyElim i,fun i => isEmptyElim i⟩
    · obtain ⟨t,ht,hs,-⟩ := exists_generic I ((gen_ne (red 0)).and (gen_ne (red s))) gen_not_period
      exact ⟨t,ht,hs⟩
  let g := ∏ i, fun s => thetaFn (s + -t i)
  let u := ∑ i, -t i
  have hc : (Fintype.card I : ℤ) = d-1 := by simp [I]; omega
  have hg : g ∈ code (d-1) u := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hc] using
      code_prod (s := Finset.univ) (fun i _ => theta_shift (-t i))
  let v : Option I → P := fun i => i.elim 0 t
  have hv : Function.Injective (red ∘ v) := by
    rintro (_|i) (_|j) e
    · rfl
    · exact False.elim ((hs j).1 e.symm)
    · exact False.elim ((hs i).1 e)
    · exact congrArg some (ht e)
  have hm : (fun z => g z • F p z (y 0)) ∈ A p d u := by
    simpa using f.mem hp hw (a := 0) (u := u) (g := g) (by simpa) (y 0)
  have hn : g s ≠ 0 := by
    rw [show g s = _ from Finset.prod_apply s _ _]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ hz =>
      (hs i).2 (red_eq_iff.mpr ((TorsionLaws.zero_iff _).mp (by rwa [sub_eq_add_neg]))).symm)
  refine smul_right_injective _ hn (congrFun (Perfect.ext (h.perfect hp hw u)
    (by simp [hc]) hv hm (hy _ _ hg) ?_) s)
  rintro (_|i)
  · simp [v,f.coordinates.norm hp]
  · have : g (t i) = 0 := by
      simp only [g,Finset.prod_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [add_neg_cancel,TorsionLaws.zero_iff]
      exact period_zero
    simp [v,this]

end Marker

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
