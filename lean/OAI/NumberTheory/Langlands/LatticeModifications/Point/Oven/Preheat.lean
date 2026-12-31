module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Oven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Preheating. -/
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Oven
open Wall Insertion Filter Topology

variable {X B I : Type*}  [LinearOrder I] [OrderTop I] [Fintype I]
  {w : Bean X B I} {J : Type*} [LinearOrder J] [Fintype J] {P : ℝ}

omit [OrderTop I] in
private lemma numbers (I : Type*) [LinearOrder I] [Fintype I] :
    ∃ a : I → ℕ, StrictMono a := by
  let s (i : I) := Finset.univ.filter (· < i)
  refine ⟨fun i => (s i).card, fun i j h => Finset.card_lt_card ⟨?_,?_⟩⟩
  · intro x h'
    simp [s] at h' ⊢
    exact h'.trans h
  · exact fun p => (show i ∉ s i by simp [s]) (p (by simp [s,h]))

private lemma tension_list (A : ℝ) :
    ∃ τ : I → ℕ, τ ⊤ = 1 ∧ (∀ i, 1 ≤ (τ i : ℝ)) ∧
      ∀ i j, i < j → A * τ j ≤ τ i := by
  obtain ⟨r,hr⟩ := numbers I
  obtain ⟨N,hN⟩ := exists_nat_gt (max A 1)
  obtain ⟨a,hn⟩ := max_lt_iff.mp hN
  refine ⟨fun i => N ^ (r ⊤ - r i), by simp, fun i => ?_, fun i j h => ?_⟩
  · rw [Nat.cast_pow]
    exact one_le_pow₀ hn.le
  · have lt := hr h
    have ub : r j ≤ r ⊤ := hr.monotone le_top
    rw [Nat.cast_pow,Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_right a.le (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hn.le (by omega)

private lemma small_cash (p : ℝ → Prop) (h : ∀ᶠ x in 𝓝 0, p x) :
    ∃ x, 0 < x ∧ Till.Cash x ∧ p x := by
  obtain ⟨⟨a,b⟩,⟨l,r⟩,sub⟩ := (nhds_basis_Ioo _).mem_iff.mp h
  obtain ⟨q,x,y⟩ := exists_rat_btwn r
  exact ⟨q,x,.cast _,sub ⟨l.trans x,y⟩⟩

omit [OrderTop I] in
private lemma crossings (T : I → ℕ) :
    ∃ (s : ℝ) (y : I → ℝ), 0 < s ∧ s ≤ 1/128 ∧ (∀ i, Till.Cash (y i)) ∧
      (∀ i, 4*s ≤ y i) ∧ (∀ i j, y i * T j ≤ 1/32) ∧
      ∀ i j, i < j → y i + 8*s ≤ y j := by
  obtain ⟨r,h⟩ := numbers I
  let n (i) := 8 * r i + 4
  obtain ⟨s,p,c,l,g⟩ := small_cash
    (fun s => s ≤ 1/128 ∧ ∀ i j, s * n i * (T j:ℝ) ≤ 1/32) (by
      refine (ge_mem_nhds (by norm_num : (0:ℝ) < 1/128)).and ?_
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      exact ((continuousAt_id.mul_const _).mul_const _).eventually
        (ge_mem_nhds (by norm_num)))
  refine ⟨s,fun i => s*n i,p,l,fun i => c.mul (.nat _),fun i => ?_,g,fun i j k => ?_⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_left ..) p.le
  · rw [mul_comm 8,← mul_add]
    exact mul_le_mul_of_nonneg_left (by
      exact_mod_cast (show n i + 8 ≤ n j by have := h k; unfold n; omega)) p.le

private lemma dose (s Z : ℝ) (p : 0 < s) (n : ℕ) :
    ∃ (τ step κ : ℝ), 0 < τ ∧ step*Z + τ ≤ s ∧ 2*τ < step ∧ Till.Cash step ∧
      0 < κ ∧ Till.Cash κ ∧ 2*κ*(n+1) ≤ τ ∧ 2*κ*(n+1) ≤ s/2 := by
  obtain ⟨x,h,c,l⟩ := small_cash (fun x => x*Z + x/4 ≤ s)
    (((continuousAt_id.mul_const _).add (continuousAt_id.div_const _)).eventually
      (ge_mem_nhds (by simpa using p)))
  obtain ⟨κ,u,d,b⟩ := small_cash (fun κ => 2*κ*(n+1) ≤ min (x/4) (s/2))
    (((continuousAt_const.mul continuousAt_id).mul_const _).eventually
      (ge_mem_nhds (by simpa using (show (0:ℝ)<min (x/4) (s/2) by positivity))))
  exact ⟨_,_,_,by positivity,l,by linarith,c,u,d,le_min_iff.mp b⟩

private lemma gold (f : Flare I) (ct : ∀ i, Till.Cash (f.t i)) (cy : ∀ i, Till.Cash (f.y i))
    (cw : Till.Cash f.w) (cd : Till.Cash f.D)
    (s : f.Shifted J) (c : Till.Cash s.step) :
    Kettle.TrueGold s := by
  have mul (k) : Till.Cash (f.mul k) := by
    cases k
    · exact Till.Cash.one.div cw
    · exact Till.Cash.one.div (ct _)
    · exact .zero
  refine ⟨mul, fun k => (Till.Cash.one.div cw).sub (mul k), fun j k => ?_⟩
  refine Till.Cash.add ?_ (c.mul (.nat (Shift.weight j k)))
  cases k
  · exact (Till.Cash.zero.sub (ct _)).div cw
  · exact ((Till.Cash.zero.sub (ct _)).sub ((cy _).mul ((ct _).sub cw))).div (ct _)
  · exact cd.sub .one

omit [Fintype I] in
private lemma milk (f : Flare I) (Z : ℝ) (h : 4 ≤ Z) (t : ∀ i, f.t i + 1 ≤ Z)
    (c) (hc : c ≠ Shade.tip) :
    f.toll (fun _ => 0) c ∈ Set.Icc (1-Z/f.w) 0 := by
  cases c with
  | hi i e =>
    constructor
    · change _ ≤ (0 - f.t i) / _
      rw [one_sub_div f.slim.ne']
      exact div_le_div_of_nonneg_right (by linarith only [t i,f.thin]) f.slim.le
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (f.pos e).le) f.slim.le
  | lo i e =>
    change (0 - f.t i - f.off i) / _ ∈ _
    constructor
    · have a : 4 ≤ Z/f.w := (le_div_iff₀ f.slim).mpr (by linarith only [f.thin,h])
      refine (show 1-Z/f.w ≤ -3 by linarith only [a]).trans ?_
      exact (le_div_iff₀ (f.pos e)).mpr (by linarith only [f.three e,f.off_small i])
    · exact div_nonpos_of_nonpos_of_nonneg
        (by linarith only [f.three e,f.off_big e]) (f.pos e).le
  | tip => contradiction

private lemma trials (f : Flare I) (pw : 1 ≤ w.K) (p : w.K^2 < P)
    (g : ∀ i j, i < j → 2*w.K*P*(f.t j+1) ≤ f.t i+1) :
    ∀ᶠ u in 𝓝[>] 0, ∀ d ∈ Set.Icc (1:ℝ) f.D, w.Trial (f.cut d) (d/4) P u := by
  have a : ∀ᶠ u in 𝓝 0, ∀ i, w.K*(P * f.cut f.D () i * u) ≤ 1 := by
    refine eventually_all.mpr fun i => ?_
    exact (continuousAt_const.mul (continuousAt_const.mul continuousAt_id)).eventually
      (ge_mem_nhds (by simp))
  have t (i) : 1 ≤ f.t i + 1 := by
    by_cases h : i = ⊤
    · rw [h,f.last,zero_add]
    · exact le_add_of_nonneg_left (f.pos h).le
  filter_upwards [a.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u k hu d hd
  change 0 < u at hu
  have q := zero_lt_one.trans_le hd.1
  have gt (i) := zero_lt_one.trans_le (t i)
  refine ⟨⟨pw,(by positivity),fun _ i => mul_pos q (gt _),fun _ i => ?_,?_,?_⟩,hu,p,?_,?_⟩
  · rw [show 4*(d/4) = d by linarith]
    exact le_mul_of_one_le_right q.le (t _)
  · intro _ i j l
    dsimp [Flare.cut]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (f.drop l) q.le
  · exact fun {_ _} h => False.elim (h (Subsingleton.elim ..))
  · intro _ i
    apply le_trans _ (k i)
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans pw)
    apply mul_le_mul_of_nonneg_right _ hu.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd.2 (gt i).le)
      (sq_nonneg _ |>.trans p.le)
  · intro _ _ i j l
    dsimp [Flare.cut]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (g i j l) q.le

public theorem load (pw : 1 ≤ w.K) (p : w.K^2 < P)
    (dim : 0 < w.F.r) (spare : w.F.r < Fintype.card J) :
    ∃ o : Oven I, o.Loaded w P J := by
  obtain ⟨T,last,large,g⟩ := tension_list (I:=I) (max 4 (2*w.K*P))
  obtain ⟨s,y,ps,tiny,cy,low,early,gaps⟩ := crossings T
  obtain ⟨τ,step,κ,tol,room,guard,c,h,kCash,mild,warm⟩ :=
    dose s (Fintype.card J * Fintype.card (Shade I)) ps w.F.r
  let N := max 4 (Finset.univ.sup T)
  let Z : ℝ := N
  have four : (4 : ℝ) ≤ Z := by unfold Z; exact_mod_cast (show 4 ≤ N from le_max_left ..)
  have top (i) : (T i : ℝ) ≤ Z := by
    unfold Z
    exact_mod_cast (show T i ≤ N from
      (Finset.le_sup (f := T) (Finset.mem_univ i)).trans (le_max_right ..))
  let o : Oven I := ⟨fun i => T i - 1,Z,κ⟩
  have E {f : Flare I} (q : f.t = o.t) (i) : f.t i + 1 = T i := by
    rw [q]
    exact sub_add_cancel (T i : ℝ) _
  have rich : 2 ≤ o.Z := (by norm_num : (2:ℝ) ≤ 4).trans four
  refine ⟨o,rich,h,fun i => ?_,?_,?_⟩
  · rw [show o.tension i = T i from sub_add_cancel (T i : ℝ) _]
    exact ⟨large i,top i⟩
  · intro f set
    refine trials _ pw p (fun i j l => ?_)
    rw [E set.t,E set.t]
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)).trans (g i j l)
  intro v D pos le far cash day
  have plus (i) : o.t i + 1 = T i := sub_add_cancel (T i : ℝ) _
  let f : Flare I :=
    { t := o.t
      y := y
      w := v
      D := D
      slack := s
      small := ps
      tiny := tiny
      slim := pos
      thin := le
      vast := far
      last := by simp [o,last]
      drop := fun {i j} l => by
        rw [plus,plus]
        exact (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)).trans (g i j l)
      switch := low
      early := fun i j => by rw [plus]; exact early i j
      gaps := fun {i j} => gaps i j }
  let st : f.Shifted J := ⟨step,τ,tol,room,guard⟩
  let m : Menu f J w.F.r :=
    { shift := st
      milk := Z/f.w
      K := κ * D
      κ := κ
      dim := dim
      spare := spare
      positive := h
      asc := le_mul_of_one_le_right h.le (Kettle.loft f)
      mild := mild
      warm := by
        change _ ≤ D*s/2
        linarith only [mul_le_mul_of_nonneg_left warm (by linarith only [far] : 0 ≤ D)]
      cash := gold f (fun i => (Till.Cash.nat _).sub .one) cy cash day st c
      hot := kCash
      cold := kCash.mul day
      cream := (Till.Cash.nat N).div cash
      sweet := (one_le_div pos).mpr (by linarith only [four,le])
      short := milk f Z four (fun i => by rw [E (f:=f) rfl]; exact top i) }
  exact ⟨f,m,⟨⟨rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Oven