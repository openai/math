module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Representative

/-!
# Elementary literal-arrow calculus for presentation representatives

`Kit` is an assembly interface containing composition and the
elementary universal properties. No volume is involved.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

lemma Inj.inr (X Y : Type) [Fintype Y] [DecidableEq Y] :
    Inj (fromRows (0 : Matrix X Y ℂ) (1 : Matrix Y Y ℂ)) := by
  intro x y h
  rw [fromRows_mulVec, fromRows_mulVec, one_mulVec, one_mulVec] at h
  exact funext fun i => congrFun h (.inr i)

lemma Surj.fst (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] :
    Surj (fromCols (1 : Matrix X X ℂ) (0 : Matrix X Y ℂ)) :=
  fun x => ⟨Sum.elim x 0, by rw [fromCols_mulVec_sumElim, one_mulVec, zero_mulVec, add_zero]⟩

variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y Z : Frame ι}

/-- Elementary laws at one scale. -/
structure KitAt (W : Env ι) (d : Bulk ι) : Prop where
  zero {X Y : Frame ι} (p : Rep W d X) (q : Rep W d Y) : p.Lit q 0
  scalar {X : Frame ι} (p : Rep W d X) (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    p.Lit p (fun i => c i • (1 : Matrix (X i) (X i) ℂ))
  comp {X Y Z : Frame ι} {p : Rep W d X} {q : Rep W d Y} {r : Rep W d Z}
    {N : Mats Z Y} {M : Mats Y X} :
    q.Lit r N → p.Lit q M → p.Lit r (fun i => N i * M i)
  rows {X Y Z : Frame ι} {p : Rep W d X} {q : Rep W d Y} {r : Rep W d Z}
    {M : Mats Y X} {N : Mats Z X} :
    p.Lit (q.sum r) (fun i => fromRows (M i) (N i)) ↔ p.Lit q M ∧ p.Lit r N
  cols {X Y Z : Frame ι} {p : Rep W d X} {q : Rep W d Y} {r : Rep W d Z}
    {M : Mats Z X} {N : Mats Z Y} :
    (p.sum q).Lit r (fun i => fromCols (M i) (N i)) ↔ p.Lit r M ∧ q.Lit r N

class Kit : Prop where
  identity {t : ℝ} (m : PortLayout) [DecidableEq m.port] :
    Cost t m m 1 0
  laws {ι : Type} {W : Env ι} {d : Bulk ι} : KitAt W d

namespace Rep

open Filter

variable {p : Rep W d X} {q : Rep W d Y} {r : Rep W d Z}
  {M : Mats Y X} {N : Mats Z Y}

lemma Lit.congr {M' : Mats Y X} (h : p.Lit q M)
    (e : ∀ᶠ i in W.U, M i = M' i) : p.Lit q M' := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,(h.and e).mono fun i hi => by rw [← hi.2]; exact hi.1⟩

lemma lit_of_cost_zero
    (h : ∀ i, ∃ E, Cost (W.t i) (p.pp i).portLayout (q.pp i).portLayout E 0 ∧
        (p.pp i).Action (q.pp i) (M i) E) :
    p.Lit q M :=
  ⟨fun _ => 0, by simpa using W.mild_const 0, .of_forall h⟩

lemma push_lit {hm : ∀ i, Surj (M i)} :
    (p.push Y M hm).Lit r N ↔ p.Lit r (fun i => N i * M i) := by
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨a,ha,h.mono ?_⟩
    rintro i ⟨E,hE,h⟩
    refine ⟨E,hE,fun v x hx => ?_⟩
    rw [← mulVec_mulVec]
    exact h ((PP.sol_push _ _ (hm i) ..).mpr ⟨_,hx,rfl⟩)
  · rintro ⟨a,ha,h⟩
    refine ⟨a,ha,h.mono ?_⟩
    rintro i ⟨E,hE,h⟩
    refine ⟨E,hE,fun v y hy => ?_⟩
    obtain ⟨x,hx,rfl⟩ := (PP.sol_push (p.pp i) _ (hm i) ..).mp hy
    rw [mulVec_mulVec]
    exact h hx

lemma lit_pull {hn : ∀ i, Inj (N i)} :
    p.Lit (r.pull Y N hn) M ↔ p.Lit r (fun i => N i * M i) := by
  simp only [Lit, pull_pp, PP.Action, PP.sol_pull, mulVec_mulVec]
  rfl

variable [Kit]

lemma lit_zero (p : Rep W d X) (q : Rep W d Y) : p.Lit q 0 :=
  Kit.laws.zero p q

lemma Lit.comp (h : q.Lit r N) (k : p.Lit q M) :
    p.Lit r (fun i => N i * M i) := Kit.laws.comp h k

lemma lit_one (p : Rep W d X) : p.Lit p 1 := by
  simpa using! Kit.laws.scalar p (fun _ => 1) (by simp)

lemma lit_rows {T : Mats Z X} :
    p.Lit (q.sum r) (fun i => fromRows (M i) (T i)) ↔ p.Lit q M ∧ p.Lit r T :=
  Kit.laws.rows

lemma lit_cols {T : Mats Z X} :
    (p.sum q).Lit r (fun i => fromCols (T i) (N i)) ↔ p.Lit r T ∧ q.Lit r N :=
  Kit.laws.cols

lemma Lit.add {T : Mats Y X} (h : p.Lit q M) (k : p.Lit q T) :
    p.Lit q (M + T) := by
  simpa [fromCols_mul_fromRows] using!
    (lit_cols.mpr ⟨h,k⟩).comp (lit_rows.mpr ⟨lit_one p,lit_one p⟩)

lemma Lit.neg (h : p.Lit q M) : p.Lit q (-M) := by
  simpa using! h.comp (Kit.laws.scalar p (fun _ => -1) (by simp))

lemma lit_push (p : Rep W d X) (Y : Frame ι) (M : Mats Y X)
    (hm : ∀ i, Surj (M i)) : p.Lit (p.push Y M hm) M := by
  simpa using push_lit.mp (lit_one (p.push Y M hm))

lemma pull_lit (q : Rep W d Y) (X : Frame ι) (M : Mats Y X)
    (hm : ∀ i, Inj (M i)) : (q.pull X M hm).Lit q M := by
  simpa using lit_pull.mp (lit_one (q.pull X M hm))

lemma merge_lit :
    (p.merge q M).Lit r N ↔ p.Lit r (fun i => N i * M i) ∧ q.Lit r N := by
  simp only [merge, push_lit, mul_fromCols, Matrix.mul_one, lit_cols]

lemma lit_guardAlong :
    p.Lit (q.guardAlong r N) M ↔ p.Lit q M ∧ p.Lit r (fun i => N i * M i) := by
  simp only [guardAlong, lit_pull, fromRows_mul, Matrix.one_mul, lit_rows]

lemma lit_merge_left (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    p.Lit (p.merge q M) M := by
  simpa using (merge_lit.mp (lit_one (p.merge q M))).1

lemma lit_merge_right (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    q.Lit (p.merge q M) 1 := (merge_lit.mp (lit_one (p.merge q M))).2

lemma guardAlong_lit_left (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    (p.guardAlong q M).Lit p 1 :=
  (lit_guardAlong.mp (lit_one (p.guardAlong q M))).1

lemma guardAlong_lit_right (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    (p.guardAlong q M).Lit q M := by
  simpa using (lit_guardAlong.mp (lit_one (p.guardAlong q M))).2

lemma Lit.pre {p' : Rep W d X} (h : p.Lit q M) (k : p'.Lit p 1) :
    p'.Lit q M := by simpa using h.comp k

lemma Lit.post {q' : Rep W d Y} (h : p.Lit q M) (k : q.Lit q' 1) :
    p.Lit q' M := by simpa using k.comp h

end Rep

section

variable {A B : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
@[simp] lemma dilation_zero (t : ℝ) :
    dilation t 0 A = 1 := by simp [dilation]

lemma dilation_mul [Fintype B] [DecidableEq B] (t s : ℝ) (M : Matrix B A ℂ) :
    dilation t s B * M = M * dilation t s A := by
  simp [dilation]

lemma dilation_comp (t s u : ℝ) :
    dilation t u A * dilation t s A = dilation t (s + u) A := by
  simp [dilation, add_div, Real.exp_add, smul_smul]

end

lemma Rep.lit_shift [Kit] (p : Rep W d X) {s t : ℝ} (h : s ≤ t) :
    (p.shift s).Lit (p.shift t) 1 := by
  rw [Rep.shift, Rep.push_lit]
  have hs : p.Lit p (fun i => dilation (W.t i) (s - t) (X i)) := by
    apply Kit.laws.scalar
    intro i
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (W.t_pos i).le
  simpa [Rep.shift, dilation_comp] using
    (p.lit_push X _ (fun i => Surj.dilation (W.t i) t _)).comp hs
