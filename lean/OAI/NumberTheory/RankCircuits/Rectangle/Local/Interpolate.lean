module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Principal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

/-- Zero collision means coprime factors, even over T. -/
lemma cop_beta {i k} (ne : i ≠ k) (h : P.c i k = 0) :
    IsCoprime (P.β i) (P.β k) := by
  have m : (1:P.T) ∈ box (P.β i) (P.β k) := by
    rw [P.box_beta ne,h,pow_zero]
    exact box_right _ _
  exact Ideal.mem_span_pair.mp m

lemma cop_beta_unit {i x} (h : ‖P.eval i x‖ = 1) :
    IsCoprime (P.β i) x := by
  obtain ⟨y,z,e⟩ := P.beta_unit _ _ h
  exact ⟨-z,y,by linear_combination e⟩


abbrev IntegralNode (v : FinEmb K p) (i : Node K J) (x : K) :=
  ‖v (i.2 x)‖ ≤ 1

lemma node_den [PrismAPI] {i : Node K J} {x : K} (h : IntegralNode v i x) :
    ∃ a b : P.T, IsCoprime (P.β i) a ∧ P.ι a * P.κ x = P.ι b := by
  obtain ⟨a,b,h,e⟩ := PrismAPI.local_frac (PrismRaw.changeColor v i.2) _ h
  exact ⟨Over.ofR _ a, Over.ofR _ b,
    P.cop_beta_unit (by rw [PrismRaw.eval_ofR]; exact h),
    by rw [← P.κ_of, ← map_mul,e,P.κ_of]⟩

variable {D : Type}

/-- Coherent assignments are integral over a whole dataset at once. -/
lemma interpolate [PrismAPI] {s : Finset D} {g : D → Node K J} {y : D → K}
    (hg : Set.InjOn g ↑s)
    (hy : ∀ i ∈ s, IntegralNode v (g i) (y i))
    (co : ∀ i ∈ s, ∀ k ∈ s, 0 < P.c (g i) (g k) → y i = y k)
    (m : D → ℕ) :
    ∃ r : P.T, ∀ i ∈ s,
      P.atX (P.β (g i) ^ m i) (P.ι r) = P.atX (P.β (g i) ^ m i) (P.κ (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i s _ ih =>
    have hi := Finset.mem_insert_self i s
    have mono := Finset.subset_insert i s
    obtain ⟨r,hr⟩ := ih (hg.mono mono) (fun k h => hy k (mono h))
      (fun j hj k hk => co j (mono hj) k (mono hk))
    obtain ⟨a,b,cop,ab⟩ := P.node_den (hy i hi)
    -- Correct r at i with coefficient restricted away from differing nodes
    let f k := P.β (g k)^m k
    let d := ∏ k ∈ s with y i ≠ y k, f k
    have c : IsCoprime (f i) (d*a) := by
      refine (IsCoprime.prod_right ?_).mul_right cop.pow_left
      intro k hk
      obtain ⟨hk,ne⟩ := Finset.mem_filter.mp hk
      exact (P.cop_beta (fun e => ne (congrArg y (hg hi (mono hk) e)))
        (Nat.eq_zero_of_not_pos (fun p => ne (co i hi k (mono hk) p)))).pow
    obtain ⟨u,w,e⟩ := c
    refine ⟨r + w*d*(b - a*r), fun k hk => ?_⟩
    change P.atX (f k) _ = _
    rw [map_add,map_add,map_mul,map_mul,map_sub,map_sub,← ab]
    simp only [map_mul]
    rcases Finset.mem_insert.mp hk with rfl|hk
    · replace e := congrArg (fun t => P.atX (f k) (P.ι t)) e
      simp [P.atX_self] at e
      linear_combination
        (P.atX (f k) (P.κ (y k)) - P.atX (f k) (P.ι r)) * e
    · rw [hr k hk]
      by_cases eq : y i = y k
      · rw [eq,sub_self,mul_zero,add_zero]
      · have dv : f k ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hk,eq⟩)
        rw [P.atX_zero.mpr (map_dvd _ dv), mul_zero, zero_mul, add_zero]

end OAI.NumberTheory.RankCircuits.WPrism
