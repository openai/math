module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Rough
public import OAI.NumberTheory.RankCircuits.XL.Pit.Count

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

open scoped Matrix

private lemma scalar {T S : Mat (F p)} (h : T*S = 1) :
    T + T.det • S = T.trace • 1 := by
  have e := congrArg (· * S) (Matrix.adjugate_mul T)
  change (_ * T) * S = (_ • (1 : Mat (F p))) * S at e
  rw [mul_assoc,h,mul_one,smul_mul_assoc,one_mul] at e
  rw [← e, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

private lemma eigen (T S X : Mat (F p)) (h : T*S = 1) (h' : S*T = 1)
    (w : F p) (hd : T.det = w) (hw : w ≠ 1) (ne : X ≠ 0)
    (eq : T * X = w • (X * T)) :
    ∃ (v : Vec p) (a : F p), v ≠ 0 ∧ T *ᵥ v = a • v := by
  have s : w • (S * X) = X * S := by
    have := congrArg (fun z => S * z * S) eq
    rw [← mul_assoc S T, h', one_mul, mul_smul_comm, smul_mul_assoc,
        mul_assoc, mul_assoc X, h, mul_one] at this
    exact this.symm
  have e : w • (X*T) + X*S = X*T + w • (X*S) := by
    have c := scalar h
    rw [hd] at c
    have central : (T+w • S)*X = X*(T+w • S) := by
      rw [c,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    rwa [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,eq,s] at central

  have xt : X*T = X*S := by
    refine smul_right_injective _ (sub_ne_zero.mpr hw) ?_
    beta_reduce
    rw [sub_smul,sub_smul,one_smul,one_smul, sub_eq_sub_iff_add_eq_add]
    exact e.trans (add_comm _ _)
  have tm : X * ((T-1) * (T+1)) = 0 := by
    have sq : (T-1) * (T+1) = T*T - 1 := by
      rw [sub_mul, mul_add, mul_one, one_mul]
      abel
    rw [sq,mul_sub, ← mul_assoc,xt,mul_assoc,h',sub_self]
  have det0 : ((T-1) * (T+1)).det = 0 := by
    by_contra hz
    exact ne (((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz)).mul_left_eq_zero.mp tm)
  rw [Matrix.det_mul,mul_eq_zero] at det0
  rcases det0 with z | z
  · obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at e
    exact ⟨v,1,hv,by rw [e,one_smul]⟩
  · obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← eq_neg_iff_add_eq_zero] at e
    exact ⟨v,-1,hv,by rw [e,neg_one_smul]⟩

theorem suffice_face (hp : 2 < (p : ℕ)) (goal : ∀ s : Face p, HasChart s.r)
    (r : LRes p p) : HasChart r := by
  by_cases ht : r.Tame
  swap
  · exact done_wild hp goal r ht
  have hw : ∀ g ∈ wild p, r.adj g = 1 := by
    intro g hg
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [r.adj_val,ht g hg,ht _ (inv_mem hg),one_mul,mul_one]
    rfl
  obtain ⟨D,hD⟩ := Dust.find r.adj
    (fun v s => (isOpen_discrete s).preimage (r.adj_continuous v)) hw
  by_cases top : ∀ x, D.Top x → x = 0
  · apply HasChart.of_cocycles
    have count := D.count_no_top top
    rw [finrank_sl] at count
    have ok (x : r.cocycles) : D.Fleck x.val := by
      have hx := r.mem_cocycles.mp x.property
      exact ⟨fun s => (isOpen_discrete s).preimage hx.1, fun g h => by rw [hD]; exact hx.2 _ _⟩
    exact count.inj (fun x => ⟨_,ok x⟩)
      (fun _ _ e => Subtype.ext (congrArg (fun v : Subtype D.Fleck => v.val) e))

  push Not at top
  obtain ⟨X,hx,ne⟩ := top
  let t := tau p
  have eq : r.rho t * X.val = ω p t • (X.val * r.rho t) := by
    rw [← r.adj_val_mul, ← hD, hx, Submodule.coe_smul_of_tower, smul_mul_assoc]
  have mul : r.rho t * r.rho t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have mul' : r.rho t⁻¹ * r.rho t = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  obtain ⟨v,a,hv,he⟩ := eigen _ _ X.val mul mul' _ (det_eq r t) (ω_tau hp)
    (fun e => ne (Subtype.ext e)) eq
  obtain ⟨u,hu⟩ := align r hv
  apply HasChart.of_tilt r u
  exact done_upper hp goal (r.tilt u)
    (fun g hg => (hu g 1 (by rw [ht g hg, Matrix.one_mulVec, one_smul])).2)
    (hu t a he).2

end OAI.NumberTheory.RankCircuits.XL.Pit
