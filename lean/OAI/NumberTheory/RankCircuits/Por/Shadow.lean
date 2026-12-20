module

public import OAI.NumberTheory.RankCircuits.Por.Car

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


variable {P : Type*} [Lattice P] [Zero P] [Kit P]
variable {Q : Type*} [Lattice Q] [Zero Q] [Kit Q]

structure Lax (F : P → Q) : Prop where
  zero : F 0 = 0
  sup (x y) : F (x ⊔ y) = F x ⊔ F y
  add (x t) : F (shift x t) = shift (F x) t
  segment (x y) {t} : UnitSeg t → F (seg x y t) ≤ seg (F x) (F y) t

lemma mono_trace : Monotone (tr : P → ℝ) :=
  StrictMono.monotone (fun _ _ => tr_strict)

lemma seg_trace (x y : P) {t} (u : UnitSeg t) :
    tr (seg x y t) = (1-t)*tr x + t*tr y := by
  let d := (1-t)*tr x + t*tr y - tr (seg x y t)
  let k := (1-t)*D 0 x + t*D 0 y - t*(1-t)*D x y - D 0 (seg x y t)
  have b (c : ℝ) : c*d ≤ k := by
    have h := cat x y (shift 0 (c/2)) u
    rw [D_sym, D_sym x (shift ..), D_sym y, D_shift,D_shift,D_shift] at h
    unfold d k
    linear_combination h
  symm
  apply sub_eq_zero.mp
  change d = 0
  by_contra n
  have h := b ((k+1)/d)
  rw [div_mul_cancel₀ _ n] at h
  linarith

lemma seg_left (x y : P) {t} (u : UnitSeg t) :
    D (seg x y t) x = t^2 * D x y := by
  have z : UnitSeg 0 := ⟨le_rfl,zero_le_one⟩
  have h := D_seg_left x y z
  have e : seg x y 0 = x := D_zero.mp <| by linarith [D_nn (seg x y 0) x]
  simpa only [e, sub_zero] using D_seg x y u z

lemma half_contraction (z x y : P) :
    D (seg z x (1/2)) (seg z y (1/2)) ≤ D x y / 4 := by
  have a := cat z x (seg z y (1/2)) half
  rw [D_sym z (seg ..), D_sym x, seg_left _ _ half] at a
  have b := cat z y x half
  rw [D_sym y x] at b
  linarith


lemma flat_of_segment {V : Type} [AddCommGroup V] [Module ℝ V] {F : V → P}
    (z : F 0 = 0)
    (s : ∀ x y, ∀ {t : ℝ}, UnitSeg t → seg (F x) (F y) t = F ((1-t) • x + t • y)) :
    Flat F := by
  have contract (x y c : V) : D (F (x+c)) (F (y+c)) ≤ D (F x) (F y) := by
    have h := half_contraction (F (x+c+c)) (F x) (F (y+y-x))
    have d := seg_left (F x) (F (y+y-x)) half
    rw [s _ _ half,s _ _ half,
      show (1-1/(2:ℝ)) • (x+c+c) + (1/(2:ℝ)) • x = x+c by module,
      show (1-1/(2:ℝ)) • (x+c+c) + (1/(2:ℝ)) • (y+y-x) = y+c by module] at h
    rw [s _ _ half,
      show (1-1/(2:ℝ)) • x + (1/(2:ℝ)) • (y+y-x) = y by module, D_sym] at d
    linarith
  have move (x y c : V) : D (F (x+c)) (F (y+c)) = D (F x) (F y) :=
    le_antisymm (contract x y c) (by simpa using contract (x+c) (y+c) (-c))
  refine ⟨⟨z,move⟩,fun x t => ?_⟩
  have short (x : V) {t} (u : UnitSeg t) : D (F (t • x)) 0 = t^2 * D (F x) 0 := by
    have h := seg_left (F 0) (F x) u
    rwa [s _ _ u,smul_zero,zero_add,z,D_sym 0] at h
  have pos (t : ℝ) (p : 0 ≤ t) : D (F (t • x)) 0 = t^2 * D (F x) 0 := by
    rcases le_total t 1 with u|u
    · exact short x ⟨p,u⟩
    have n := (zero_lt_one.trans_le u).ne'
    have h := short (t • x) ⟨inv_nonneg.mpr p,inv_le_one_of_one_le₀ u⟩
    rw [inv_smul_smul₀ n] at h
    rw [h]
    field_simp
  rcases le_total 0 t with p|p
  · exact pos t p
  have h := move (t • x) 0 (-t • x)
  rw [zero_add,show t • x + -t • x = 0 by module,z,D_sym,pos _ (neg_nonneg.mpr p), neg_sq] at h
  exact h.symm

namespace Lax
variable {F : P → Q} (h : Lax F)
include h

lemma mono : Monotone F :=
  fun _ _ e => sup_eq_right.mp (by rw [← h.sup, sup_eq_right.mpr e])

lemma tilt : Tilt (fun x => -tr (F x)) where
  zero := by rw [h.zero,tr_zero,neg_zero]
  conc x y _ u := by
    have l := mono_trace (h.segment x y u)
    rw [seg_trace _ _ u] at l
    linarith
  modular x y := by
    rw [h.sup]
    have l : tr (F (x ⊓ y)) ≤ tr (F x ⊓ F y) :=
      mono_trace (le_inf (h.mono inf_le_left) (h.mono inf_le_right))
    linarith [tr_sort (F x) (F y)]

variable (A : Plane P) (z : ∀ v, tr (F (A.base v)) = 0)
include z

lemma chart : Chart (fun f => F (A.render f)) := by
  have act := h.tilt.active_of_aff A (by
    intro v c
    rw [h.add,h.add,tr_shift,tr_shift,z,z]
    linarith)
  apply Chart.of_sort
  · rw [A.render_zero,h.zero]
  · intro _ p c; rw [A.render_shift p,h.add]
  · exact (LL.times act (-1)).congr (by intros; ring)
  · exact fun p q e => h.mono (A.mono p q e)
  · intro _ _ p q; left; rw [A.render_sup p q, h.sup]

lemma flat : Flat (fun v => F (A.base v)) := by
  apply flat_of_segment (by rw [A.flat.base,h.zero])
  intro x y t u
  refine (eq_of_trace ?_ ?_).symm
  · rw [← A.flat.seg_eq x y u]
    exact h.segment _ _ u
  · rw [z, seg_trace _ _ u,z,z]; ring

/-- Push-forward of a plane and of all its renders. -/
lemma shadow : ∃ B : Plane Q,
    (∀ v, B.base v = F (A.base v)) ∧
    (∀ {f}, PL f → B.render f = F (A.render f)) := by
  refine ⟨⟨_,h.flat A z⟩,fun _ => rfl,?_⟩
  intro f p
  symm
  apply (h.chart A z).render _ p
  exact fun v => congrArg F (A.aim_eq v)
