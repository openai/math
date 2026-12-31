module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.GrowWeb
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Web.Good.WebCompare

/-!
# The slitted-ray comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
variable {F : Family D} {z : Vec I}

omit [Fintype I] in
theorem Tie.premium (t : Tie F z) {ε} (p : 0 < ε)
    (h : ∀ i, i ≠ t.x → i ≠ t.y → z i < 1-ε)
    (w : Vec I) (e : w t.x = 1-ε) (a : Agree w z t.x)
    (i j) (d : i ≠ j) :
    min (z i) (z j) =
      min (w i) (w j) + branchExtra t.x t.y (1+ε) i j := by
  classical
  have k : 1-ε ≤ (1:ℝ) := by linarith
  unfold branchExtra
  split
  next u =>
    rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [e,a _ t.d.symm,t.yj,t.xi,min_self,min_eq_left k]; ring
    · rw [e,a _ t.d.symm,t.yj,t.xi,min_self,min_eq_right k]; ring
  next u =>
    rw [add_zero]
    by_cases ix : i = t.x
    · subst i
      have l := (h j d.symm (fun f => u (.inl ⟨rfl,f⟩))).le
      rw [t.xi,e,a _ d.symm,min_eq_right (l.trans k),min_eq_right l]
    by_cases jx : j = t.x
    · subst j
      have l := (h i d (fun f => u (.inr ⟨f,rfl⟩))).le
      rw [t.xi,e,a _ d,min_eq_left (l.trans k),min_eq_left l]
    rw [a _ ix,a _ jx]

variable {E : Experiments D}

theorem Broker.branch (m : Broker F E) (t : Tie F z) :
    ∃ B, E.Branch z t.x t.y B := by
  classical
  obtain ⟨W,g⟩ := F.web z
  have a := g.tie t (m z)
  choose B b using fun r (h : 1 < r) => g.high t h.le
  let C (r) := if h : 1 < r then B r h else E.atPrice z
  have v {r} (h : 1 < r) : W.View t r z (C r) (branchExtra t.x t.y r) := by
    simpa [C,h] using b r h
  refine ⟨C,fun _ h => (v h).edges g, fun _ h => (v h).totals, ?_, ?_, ?_⟩
  · intro r h p d c
    rw [← (v h).call,← a.call,W.pay_eq,W.pay_eq]
    exact congrArg (c - ·) (g.passive t (p := tag p) h.le d c)
  · intro r R h l
    have k := h.trans l
    have d := sub_pos.mpr k
    let q : Fraction := ⟨(r-1)/(R-1), div_pos (sub_pos.mpr h) d,
      (div_lt_one d).mpr (by linarith)⟩
    have n : q.val * (R-1) = r-1 := div_mul_cancel₀ _ d.ne'
    refine g.compare a (v h) (v k) q (by linarith) (mem_univ _) ?_
    intro i j _ u _
    by_cases zu : u = 0
    · by_cases s : isPair t.x t.y i j
      · simp only [plusPrice,zu,ite_true,branchExtra,s,add_zero]
        linarith only [n]
      · simp only [plusPrice,zu,ite_true,branchExtra,s,ite_false,add_zero]; ring
    · simp only [plusPrice,ite_eq_right zu,add_zero]; ring
  · intro ε pe h w e l
    have p := pe.1
    let y : Vec I := ⟨w, fun i => by
      by_cases k : i = t.x
      · rw [k,e]
        exact sub_pos.mpr pe.2
      · rw [l _ k]
        exact z.pos _⟩
    have yi : y t.x = 1-ε := e
    have u := g.low (v := y) t l (by rw [yi]; linarith) (m y)
    have d : 1 < 1+ε := by linarith
    refine g.compare u a (v d) ⟨1/2,by constructor <;> norm_num⟩
      (by rw [yi]; dsimp; ring) (mem_singleton _) ?_
    intro i j k r hr
    rw [mem_singleton_iff] at hr; subst r
    simp only [plusPrice,slicePrice,Real.exp_zero,one_mul,ite_true,add_zero]
    linarith only [t.premium p h y yi l i j k]

theorem Broker.branched (m : Broker F E) (hp : 0 < period D) :
    E.Branched where
  totals {I} _ z h := by
    let := Fintype.ofFinite I
    exact (m ⟨z,h⟩).totals hp
  branches {I} _ z h x y d i j := by
    let := Fintype.ofFinite I
    exact m.branch (z := ⟨z,h⟩) ⟨hp,x,y,d,i,j⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
