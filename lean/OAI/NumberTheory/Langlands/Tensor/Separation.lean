module

public import OAI.NumberTheory.Langlands.Tensor.Price.Cone

/-!
# Max-plus separation

Extract additive members of compact cones. Key window argument:
if `p(y^n) ≤ p(x^n)+n a`, then maximum over translates by the mixed
powers `y^i x^(n-1-i)`, debiting `i b` with `b > a`, satisfies finitary
increment inequalities, from x to y. Shifting i matches terms across
the two sides; for endpoints use the hypothesis, up to bounded cost for
the extra context, dominated by `n(b-a)` if n is large enough.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor

open Filter Topology


private theorem compact_patch {A : Type*} [TopologicalSpace A] {ι : Type*} {S : Set A}
    (hS : IsCompact S) (P : ι → A → Prop) (hc : ∀ i, IsClosed {x | P i x})
    (h : ∀ u : Finset ι, ∃ x ∈ S, ∀ i ∈ u, P i x) :
    ∃ x ∈ S, ∀ i, P i x := by
  simpa only [Set.Nonempty, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] using
    hS.inter_iInter_nonempty (fun i => {x | P i x}) hc (by
      simpa only [Set.Nonempty, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq])

namespace Price.Cone

variable {X K : Type} [Field K] {S : Set (Price X K)} {x y : Test X K}

private theorem window (hS : Cone S) (hx : x ≠ 0) (hy : y ≠ 0) (n : ℕ) (hn : 0 < n)
    (p : Price X K) (hp : p ∈ S) (b : ℝ) :
    ∃ q ∈ S, ∀ z, p (z*y^n) ≤ p (z*x^n) + ↑(n*b : ℝ) →
      q (y*z) ≤ q (x*z) + ↑b := by
  let t (i : Fin n) := y^i.val * x^(n-1-i.val)
  let w (i : Fin n) := -(i.val*b)
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨q,hq,c,h⟩ := hS.normalize hp t
    (fun _ => mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hx)) w
  refine ⟨q,hq,fun z hz => ?_⟩
  obtain ⟨i,e⟩ := h.attained (y*z)
  rw [e]
  by_cases hi : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,hi⟩
    refine le_trans ?_ (add_le_add_left (h.le j _) _)
    have ht : y*z*t i = x*z*t j := by
      dsimp [t,j]
      rw [show n-1-i.val = n-1-(i.val+1)+1 by omega, pow_succ, pow_succ]
      ac_rfl
    rw [ht, add_assoc, ← WithBot.coe_add]
    rw [show w j - c + b = w i - c by dsimp [w,j]; push_cast; ring]
  · have hn' : i.val+1 = n := by omega
    let j : Fin n := ⟨0,hn⟩
    refine le_trans ?_ (add_le_add_left (h.le j _) _)
    have ht : y*z*t i = z*y^n := by
      dsimp [t]
      rw [show n-1-i.val = 0 by omega, pow_zero, mul_one]
      rw [mul_comm y z, mul_assoc, ← pow_succ', hn']
    have ht' : x*z*t j = z*x^n := by
      dsimp [t,j]
      rw [pow_zero, one_mul, mul_comm x z, mul_assoc,
        ← pow_succ', Nat.sub_add_cancel hn]
    rw [ht, ht']
    refine (add_le_add_left hz _).trans ?_
    rw [add_assoc, add_assoc, ← WithBot.coe_add, ← WithBot.coe_add]
    have e' : (n:ℝ) = i.val+1 := by exact_mod_cast hn'.symm
    rw [show n*b+(w i-c) = w j - c + b by dsimp [w,j]; rw [e']; push_cast; ring]

private theorem orient_lt (hS : Cone S) (hx : x ≠ 0) (hy : y ≠ 0)
    {a b : ℝ} (hab : a < b)
    (h : ∃ᶠ n : ℕ in atTop, ∃ p ∈ S, p (y^n) ≤ p (x^n) + ↑(n*a : ℝ)) :
    ∃ q ∈ S, q.Increase x y (↑b) := by
  have hne : S.Nonempty := by
    obtain ⟨_,p,hp,_⟩ := h.exists
    exact ⟨p,hp⟩
  choose C hC using hS.bounded_gap hne
  apply compact_patch hS.compact (fun z q => q (y*z) ≤ q (x*z)+↑b)
    (fun _ => isClosed_le (continuous_at_test _) ((continuous_at_test _).add continuous_const))
  intro u
  have ev : ∀ᶠ n : ℕ in atTop, ∀ z ∈ u, n*a + C z ≤ n*b := by
    apply u.eventually_all.mpr
    intro z _
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C z/(b-a)))]
      with n hn
    have := (div_le_iff₀ (sub_pos.mpr hab)).mp hn
    linarith
  obtain ⟨n,⟨p,hp,hn⟩,hn0,hn'⟩ := (h.and_eventually ((eventually_gt_atTop 0).and ev)).exists
  obtain ⟨q,hq,hq'⟩ := hS.window hx hy n hn0 p hp b
  obtain ⟨r,hr,er⟩ := hS.shift hp (pow_ne_zero n hx)
  obtain ⟨s,hs,es⟩ := hS.shift hp (pow_ne_zero n hy)

  refine ⟨q,hq,fun z hz => hq' z ?_⟩
  rw [er, es]
  refine (add_le_add hn (hC z s hs r hr)).trans ?_
  rw [add_add_add_comm, ← WithBot.coe_add]
  exact add_le_add_right (WithBot.coe_le_coe.mpr (hn' z hz)) _

/-- Impose one increment constraint while keeping the compact cone nonempty. -/
theorem orient (hS : Cone S) (hx : x ≠ 0) (hy : y ≠ 0) {a : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, ∃ p ∈ S, p (y^n) ≤ p (x^n) + ↑(n*a : ℝ)) :
    ∃ q ∈ S, q.Increase x y (↑a) := by
  have : ∃ q ∈ S, ∀ b : Set.Ioi a, q.Increase x y (↑(b:ℝ)) := by
    classical
    apply compact_patch hS.compact _ (fun _ => isClosed_increase ..)
    intro u
    let b₀ : Set.Ioi a := ⟨a+1,lt_add_one a⟩
    let v := insert b₀ u
    let b := v.min' (Finset.insert_nonempty ..)
    obtain ⟨q,hq,hq'⟩ := hS.orient_lt hx hy b.property h
    exact ⟨q,hq,fun c hc z => (hq' z).trans (add_le_add_right
      (WithBot.coe_le_coe.mpr (show (b : ℝ) ≤ c from v.min'_le c (Finset.mem_insert_of_mem hc))) _)⟩
  obtain ⟨q,hq,hq'⟩ := this
  refine ⟨q,hq,fun z => ?_⟩
  apply ge_of_tendsto (x := 𝓝[>] a)
    (tendsto_const_nhds.add (WithBot.continuous_coe.tendsto a |>.mono_left nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact hq' ⟨b,hb⟩ z



private def Decides (x : Test X K) (a : ℝ) (p : Price X K) : Prop :=
  p.Increase 1 x (↑a) ∨ p.Increase x 1 (↑(-a))

/-- Can decide one comparison of incremental cost with a number. -/
private theorem decide_one (hS : Cone S) (hne : S.Nonempty) (hx : x ≠ 0) (a : ℝ) :
    ∃ U, Cone U ∧ U.Nonempty ∧ U ⊆ S ∧ ∀ p ∈ U, Decides x a p := by
  by_cases h : ∃ᶠ n : ℕ in atTop, ∃ p ∈ S,
    p (x^n) ≤ p (1^n) + ↑(n*a : ℝ)
  · obtain ⟨p,hp,hp'⟩ := hS.orient one_ne_zero hx h
    exact ⟨_, hS.impose_one .., ⟨p,hp,hp'⟩, Set.inter_subset_left, fun _ h => Or.inl h.2⟩
  · have k : ∃ᶠ n : ℕ in atTop, ∃ p ∈ S, p (1^n) ≤ p (x^n) + ↑(n*(-a) : ℝ) := by
      apply Eventually.frequently
      obtain ⟨p,hp⟩ := hne
      filter_upwards [not_frequently.mp h] with n hn
      have hlt : p (1^n) + ↑(n*a : ℝ) < p (x^n) :=
        lt_of_not_ge (fun h => hn ⟨p,hp,h⟩)
      refine ⟨p,hp,le_trans ?_ (add_le_add_left hlt.le _)⟩
      rw [add_assoc, ← WithBot.coe_add, mul_neg, add_neg_cancel, WithBot.coe_zero, add_zero]
    obtain ⟨p,hp,hp'⟩ := hS.orient hx one_ne_zero k
    exact ⟨_, hS.impose_one .., ⟨p,hp,hp'⟩, Set.inter_subset_left, fun _ h => Or.inr h.2⟩

private theorem decide_all (hS : Cone S) (hne : S.Nonempty) :
    ∃ p ∈ S, ∀ i : {x : Test X K // x ≠ 0} × ℝ, Decides i.1 i.2 p := by
  classical
  apply compact_patch hS.compact
  · intro i
    exact (isClosed_increase ..).union (isClosed_increase ..)
  intro u
  induction u using Finset.induction_on generalizing S with
  | empty => simpa [Set.Nonempty] using hne
  | insert i u _ ih =>
    obtain ⟨U,hU,hne',hUS,hd⟩ := hS.decide_one hne i.1.property i.2
    obtain ⟨p,hp,hp'⟩ := ih hU hne'
    refine ⟨p,hUS hp,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hd p hp
    · exact hp' j hj

/-- Additive eigenprice by deciding all incremental comparisons. -/
theorem additive (hS : Cone S) (hne : S.Nonempty) :
    ∃ p ∈ S, ∀ x y, p (x * y) = p x + p y := by
  obtain ⟨p,hp,h⟩ := hS.decide_all hne
  refine ⟨p,hp,fun x y => ?_⟩
  have hu := hS.unit hp
  have hz : p 0 = ⊥ := (hS.bot hp).mpr rfl
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hz]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [hz]
  have v z (hz : z ≠ 0) : ∃ a : ℝ, ↑a = p z :=
    WithBot.ne_bot_iff_exists.mp (mt (hS.bot hp).mp hz)
  obtain ⟨a, ha⟩ := v x hx
  obtain ⟨b, hb⟩ := v y hy
  obtain ⟨c, hc⟩ := v _ (mul_ne_zero hx hy)
  rw [← ha, ← hb, ← hc, ← WithBot.coe_add, WithBot.coe_eq_coe]
  have d : Decides x ((a+(c-b))/2) p := h ⟨⟨x,hx⟩,_⟩
  rcases d with d | d
  · have d₀ := d.eval
    have d₁ := d y
    rw [hu, zero_add, ← ha, WithBot.coe_le_coe] at d₀
    rw [one_mul, ← hc, ← hb, ← WithBot.coe_add, WithBot.coe_le_coe] at d₁
    linarith
  · have d₀ := d.eval
    have d₁ := d y
    rw [hu, ← ha, ← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe] at d₀
    rw [one_mul, ← hc, ← hb, ← WithBot.coe_add, WithBot.coe_le_coe] at d₁
    linarith


/-- Extract additive member witnessing a difference seen on large powers. -/
theorem separate (hS : Cone S) (hx : x ≠ 0) (hy : y ≠ 0) {d : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, ∃ p ∈ S, p (x^n) + ↑(n*d : ℝ) ≤ p (y^n)) :
    ∃ p ∈ S, (∀ u v, p (u * v) = p u + p v) ∧ p x + ↑d ≤ p y := by
  obtain ⟨p,hp,hp'⟩ := hS.orient hy hx (a := -d) (h.mono (by
    rintro n ⟨p,hp,h⟩
    refine ⟨p,hp,le_trans ?_ (add_le_add_left h _)⟩
    rw [add_assoc, ← WithBot.coe_add, mul_neg, add_neg_cancel, WithBot.coe_zero, add_zero]))
  obtain ⟨q,⟨hq,hq'⟩,add⟩ := (hS.impose_one ..).additive ⟨p,hp,hp'⟩
  refine ⟨q,hq,add,(add_le_add_left hq'.eval _).trans ?_⟩
  rw [add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]


theorem attain (hS : Cone S) (hne : S.Nonempty) (x : Test X K) :
    ∃ p ∈ S, (∀ u v, p (u * v) = p u + p v) ∧
      ∀ r : ℝ, p x < ↑r → ∀ᶠ n : ℕ in atTop, ∀ q ∈ S, q (x^n) < ↑(n*r : ℝ) := by
  let Z : Set (Price X K) := {p | ∀ u v, p (u * v) = p u + p v}
  have hZ : IsClosed Z := by
    simp only [Z, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_at_test _) ((continuous_at_test _).add (continuous_at_test _))
  obtain ⟨p,⟨hp,add⟩,hm⟩ := (hS.compact.inter_right hZ).exists_isMaxOn (hS.additive hne)
    (continuous_at_test x).continuousOn
  refine ⟨p,hp,add,fun r hr => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact fun q hq => ((hS.bot hq).mpr (zero_pow hn.ne')).trans_lt (WithBot.bot_lt_coe _)
  by_contra! k
  obtain ⟨q,hq,aq,k⟩ := hS.separate one_ne_zero hx (d := r) (k.mono (by
    rintro n ⟨q,hq,h⟩
    exact ⟨q,hq,by rwa [one_pow, hS.unit hq, zero_add]⟩))
  rw [hS.unit hq, zero_add] at k
  exact hr.not_ge (k.trans (hm (show q ∈ S ∩ Z from ⟨hq,aq⟩)))

end Price.Cone

theorem gaugeProof [UpgradeAPI] : GaugeAPI where
  separate := by
    intro X K _ _ τ c p hp x y hx hy d h
    obtain ⟨q,⟨hq,hinh⟩,hm,hq'⟩ := ((Price.cone_gauge τ c).impose p.Increase).separate hx hy
      (Eventually.frequently (Eventually.of_forall (fun n =>
        ⟨p,⟨hp,fun _ _ _ h => h⟩,h n⟩)))
    exact ⟨q,hq.weakLaw hm,hq,hinh,hq'⟩
  attain := by
    intro X K _ _ τ c p hp x
    obtain ⟨q,⟨hq,hinh⟩,hm,h⟩ := ((Price.cone_gauge τ c).impose p.Increase).attain
      ⟨p,hp,fun _ _ _ h => h⟩ x
    exact ⟨q,hq.weakLaw hm,hq,hinh,fun r hr =>
      eventually_atTop.1 ((h r hr).mono fun _ hn => hn p ⟨hp,fun _ _ _ h => h⟩)⟩

end OAI.NumberTheory.Langlands.Tensor
