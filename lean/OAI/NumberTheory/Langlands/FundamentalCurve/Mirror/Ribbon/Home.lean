module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Rollback
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon.Law.Divisor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon.Cover

/-! Law after rollback. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


open Filter

namespace Ribbon

variable {C : Ac.{0}} [Abel C] [Space C] {X : C} [Phases]
variable [Division] [TorsionData] [UnaryLaws] [PhaseLaws]
variable {S R : Ribbon X} {n : ℤ} [NeZero n]
variable {d : ℤ} {u : P} {f : P → El X}

lemma Law.deck_force (h : S.Law)
    (hf : (fun x => f (n*x)) ∈ S.tape (n^2*d) (n*u))
    (he : ∀ l, Period l → ∀ᶠ x in gen, f (x+l) = multiplier d u l x • f x) :
    DeckWord d u f := by
  intro x l hl
  have hn : (n:P) ≠ 0 := by exact_mod_cast NeZero.ne n
  have lhs : (fun y => f (n*y+l)) ∈ S.tape (n^2*d) (n*u + n*(d*l)) := by
    convert h.shift hf (l/n) using 2
    · push_cast; field_simp
    · rw [mul_add,mul_div_cancel₀ _ hn]
  have rhs : (fun y => multiplier d u l (n*y) • f (n*y)) ∈
      S.tape (n^2*d) (n*u + n*(d*l)) := by
    have hp : Period (n*(d*l)) := by simpa using (hl.zsmul d).zsmul n
    convert Tape.scale_mem (multiplier d u l 0) (h.with_phase hf hp) using 1
    funext y
    simp only [Pi.smul_apply,multiplier, phase_int,smul_smul,phase_add_right,
      mul_zero,phase_zero_right]
    ring_nf
  have eq := h.zero (Tape.sub_mem _ lhs rhs) (by
    filter_upwards [(gen_mul hn).eventually (he l hl)] with y hy
    simp [hy])
  simpa [mul_div_cancel₀ _ hn] using congrFun (sub_eq_zero.mp eq) (x/n)

lemma Rollback.law [TorsionLaws] (hr : S.Rollback R n) (h : S.Law) : R.Law where
  deck hf := (hr.mp hf).2
  shift {d u f} hf a := by
    obtain ⟨hf,he⟩ := hr.mp hf
    refine hr.mpr ⟨?_,fun x l hl => ?_⟩
    · have hn : (n:P) ≠ 0 := by exact_mod_cast NeZero.ne n
      convert h.shift hf (a/n) using 2
      · push_cast; field_simp
      · rw [mul_add,mul_div_cancel₀ _ hn]
    · dsimp only; rw [add_right_comm, he _ hl,multiplier,multiplier,mul_add]
      ring_nf
  mul {d u f} hf {e v g} hg := by
    obtain ⟨hf,he⟩ := hr.mp hf
    refine hr.mpr ⟨?_, fun x l hl => ?_⟩
    · rw [mul_add,mul_add]; exact h.mul hf (code_scale hg n)
    · dsimp only; rw [he _ hl,(mem_code.mp hg).1 _ _ hl,multiplier_mul]; module
  div {d u f} hf {a} hz := by
    obtain ⟨hf,he⟩ := hr.mp hf
    let t (x) := thetaFn (x + -a)
    have mt : t ∈ code 1 (-a) := theta_shift _
    have gen : ∀ᶠ x in gen, t x ≠ 0 := by
      simp only [t, Ne,TorsionLaws.zero_iff]
      exact (gen_add _).eventually gen_not_period
    have hn : (n:P) ≠ 0 := by exact_mod_cast NeZero.ne n
    have mc := code_scale mt n
    rw [mul_one,← grid_card,← Finset.card_univ] at mc
    have hp (i) : Period (n*grid n a i-a) := red_eq_iff.mp (grid_red_mul _ _)
    obtain ⟨w,hw,eq⟩ := h.div_all _ (grid_injective a) _ mc
      (fun e => ((gen_mul hn).eventually gen).exists.elim (fun x hx => hx (congrFun e x)))
      (fun i _ => (TorsionLaws.zero_iff _).mpr (by simpa [sub_eq_add_neg] using hp i)) hf
      (fun i _ => by simpa [hz] using he a (hp i))
    let v x := w (x/n)
    have vv x : v (n*x) = w x := by unfold v; rw [mul_div_cancel_left₀ _ hn]
    have e x : f x = t x • v x := by simpa [mul_div_cancel₀ _ hn,v] using eq (x/n)
    have mem : (fun x => v (n*x)) ∈ S.tape (n^2*(d-1)) (n*(u+a)) := by
      rw [Finset.card_univ, grid_card, mul_neg,sub_neg_eq_add] at hw
      simpa only [mul_sub,mul_one,mul_add,vv] using hw
    refine ⟨v, hr.mpr ⟨mem,h.deck_force mem ?_⟩, by simpa [t,sub_eq_add_neg] using e⟩
    intro l hl
    filter_upwards [(gen_add l).eventually gen] with x hx
    apply (smul_right_inj hx).mp
    have me := (multiplier_mul (d-1) 1 (u+a) (-a) l x)
    rw [sub_add_cancel, ← sub_eq_add_neg, add_sub_cancel_right] at me
    rw [← e,he _ hl,e,(mem_code.mp mt).1 _ _ hl,me]; module

variable [TorsionLaws] [Measured C]

omit [Division] [TorsionData] [UnaryLaws] [PhaseLaws] [TorsionLaws] [NeZero n] [Measured C] in
lemma Rollback.covered (hr : S.Rollback R n) : R.Covered S n :=
  fun _ _ _ hf => (hr.mp hf).1

omit [UnaryLaws] [PhaseLaws] [TorsionLaws] in
lemma Law.mass_flat (h : S.Law) (hd : d ≠ 0) (u v) :
    (S.tape d u).mass = (S.tape d v).mass := by
  have le (u v) : (S.tape d u).mass ≤ (S.tape d v).mass := by
    let a : P := (v-u)/d
    have he : u + d*a = v := by rw [show a = (v-u)/d from rfl,
      mul_div_cancel₀ _ (by exact_mod_cast hd), add_sub_cancel]
    have route : (S.tape d u).routes (S.tape d v) (·+a) (fun _ => aid _) := fun _ hf => by
      simpa [he] using h.shift hf a
    exact route.mass_le (fun _ _ hz => funext fun x => by simpa using hz (x-a))
  exact (le u v).antisymm (le v u)

lemma Rollback.mass (hr : S.Rollback R n) (h : S.Law) (hd : d ≠ 0) (u) :
    (S.tape (n^2*d) 0).mass = (n:ℝ)^2 * (R.tape d u).mass := by
  rw [(hr.law h).mass_flat hd u 0]
  refine (by simpa using h.rollback_mass n (u:=0) hr hd :
    _ ≤ _).antisymm ?_
  have le := Covered.load_rank (n:=n) (hr.law h) (d:=d) (fun _ => le_rfl)
    (hr.covered.has_tape h (fun _ => le_rfl))
  simp_rw [(hr.law h).mass_flat hd (grid _ _ _) 0] at le
  simpa [sq] using le

lemma Rollback.full {c : ℝ} (hr : S.Rollback R n) (h : S.Full ((n:ℝ)^2*c)) :
    R.Full c where
  toLaw := hr.law h.toLaw
  high := by
    have tend : Tendsto (fun d => n^2*d) atTop atTop :=
      tendsto_id.const_mul_atTop' (sq_pos_of_ne_zero (NeZero.ne n))
    filter_upwards [tend.eventually h.high, eventually_gt_atTop 0] with d hd hd' u
    refine mul_left_cancel₀ (show (n:ℝ)^2 ≠ 0 by exact_mod_cast pow_ne_zero _ (NeZero.ne n)) ?_
    rw [← hr.mass h.toLaw hd'.ne',hd]; push_cast; ring

end Ribbon

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
