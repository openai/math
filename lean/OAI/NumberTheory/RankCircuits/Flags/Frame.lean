/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Leakage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Certificate that tracks subspaces in a distributive lattice as sets of
atoms. A subspace is marked present at atom i when it contains low i;
absent if it's contained in high i. The atoms are gaps between pre and post
in a chain from ⊥ to ⊤. We allow zero-length gaps. -/
structure Frame (V : C.Obj) where
  index : NSA.Obj.{0}
  [small : G.Small index]
  pre : index → V.Sub
  post : index → V.Sub
  low : index → V.Sub
  high : index → V.Sub
  legal_pre : Legal pre
  legal_post : Legal post
  legal_low : Legal low
  legal_high : Legal high
  join i : pre i ⊔ low i = post i
  meet i : post i ⊓ high i = pre i
  telescope (h : V.Sub → G.R) (lh : Legal h) :
    Scale.sum (fun i => h (post i) - h (pre i)) = h ⊤ - h ⊥

namespace Frame
open Tally
attribute [instance] small
attribute [legal] legal_pre legal_post legal_low legal_high

def gap (h : V.Sub → G.R) (a b : V.Sub) := h (a ⊓ b) + h (a ⊔ b) - h a - h b

@[legal] theorem legal_gap : Legal (@gap G κ C) := by unfold gap; legal

theorem gap_of_le (h : V.Sub → G.R) {a b} (k : a ≤ b) : gap h a b = 0 := by
  rw [gap,inf_of_le_left k,sup_of_le_right k]; ring

theorem gap_of_ge (h : V.Sub → G.R) {a b} (k : b ≤ a) : gap h a b = 0 := by
  rw [gap,inf_of_le_right k,sup_of_le_left k]; ring

variable (F : V.Frame)

def step (h : V.Sub → G.R) (i : F.index) := h (F.post i) - h (F.pre i)
def mass := F.step Sub.dim
def defect (h : V.Sub → G.R) (a : V.Sub) :=
  Scale.sum (fun i => gap h (F.pre i) (F.post i ⊓ a))

@[legal] theorem legal_step : Legal F.step := by unfold step; legal
@[legal] theorem legal_mass : Legal F.mass := by unfold mass; legal
@[legal] theorem legal_defect : Legal F.defect := by unfold defect; legal

theorem pre_le_post (i) : F.pre i ≤ F.post i := by rw [← F.join]; exact le_sup_left
theorem low_le_post (i) : F.low i ≤ F.post i := by rw [← F.join]; exact le_sup_right
theorem pre_le_high (i) : F.pre i ≤ F.high i := by rw [← F.meet]; exact inf_le_right

theorem sum_step (h : V.Sub → G.R) (l : Legal h := by legal) :
    Scale.sum (F.step h) = h ⊤ - h ⊥ := F.telescope h l

@[simp] theorem sum_mass : Scale.sum F.mass = V.dim := by rw [mass,F.sum_step _]; simp

@[trop_trigger mass] theorem mass_nonneg (i) : 0 ≤ F.mass i :=
  sub_nonneg.mpr (Sub.dim_mono (F.pre_le_post i))

theorem post_eq_pre {i} (z : F.mass i = 0) : F.post i = F.pre i := by
  exact (Sub.eq_of_le_of_dim_ge (F.pre_le_post i) (sub_eq_zero.mp z).le).symm

theorem step_zero {i} (z : F.mass i = 0) (h) : F.step h i = 0 := by simp [step,F.post_eq_pre z]

theorem cross_zero {i} (h : F.low i ≤ F.high i) : F.mass i = 0 := by
  have k : F.post i ≤ F.high i := by rw [← F.join]; exact sup_le (F.pre_le_high i) h
  rw [mass,step,← F.meet,inf_of_le_left k,sub_self]

theorem in_step {a : V.Sub} {i} (h : F.low i ≤ a) :
    F.pre i ⊔ (F.post i ⊓ a) = F.post i :=
  le_antisymm (sup_le (F.pre_le_post i) inf_le_left)
    ((F.join i).symm.le.trans (sup_le_sup le_rfl (le_inf (F.low_le_post i) h)))

theorem outside {a : V.Sub} {i} (h : a ≤ F.high i) : F.post i ⊓ a ≤ F.pre i := by
  rw [← F.meet]; exact inf_le_inf le_rfl h

theorem defect_bot (h : V.Sub → G.R) (l : Legal h := by legal) :
    F.defect h ⊥ = 0 := by
  unfold defect; focus_sum
  intro i; apply gap_of_ge; simp

theorem defect_top (h : V.Sub → G.R) (l : Legal h := by legal) :
    F.defect h ⊤ = 0 := by
  unfold defect; focus_sum
  intro i; exact gap_of_le _ (le_inf (F.pre_le_post i) le_top)

@[simp] theorem defect_dim (a) : F.defect Sub.dim a = 0 := by
  unfold defect; focus_sum
  intro i; rw [gap,Sub.dim_inf_add_sup]; ring

structure Marks (a : V.Sub) (p : F.index → Prop) : Prop where
  legal : Legal p
  yes {i} : p i → F.low i ≤ a
  no {i} : ¬p i → a ≤ F.high i

theorem marks_top : F.Marks ⊤ (fun _ => True) := ⟨by legal,fun _ => le_top,by simp⟩
theorem marks_bot : F.Marks ⊥ (fun _ => False) := ⟨by legal,by simp,fun _ => bot_le⟩

variable {F} {a b : V.Sub} {p q : F.index → Prop}

theorem Marks.congr (h : F.Marks a p) (e : ∀ i, p i ↔ q i) : F.Marks a q :=
  (funext fun i => propext (e i)) ▸ h

theorem Marks.inf (h : F.Marks a p) (k : F.Marks b q) :
    F.Marks (a ⊓ b) (fun i => p i ∧ q i) where
  legal := by have hp : Legal p := h.legal; have hq : Legal q := k.legal; legal
  yes e := le_inf (h.yes e.1) (k.yes e.2)
  no e := (not_and_or.mp e).elim (fun x => inf_le_left.trans (h.no x))
    (fun x => inf_le_right.trans (k.no x))

theorem Marks.sup (h : F.Marks a p) (k : F.Marks b q) :
    F.Marks (a ⊔ b) (fun i => p i ∨ q i) where
  legal := by have hp : Legal p := h.legal; have hq : Legal q := k.legal; legal
  yes e := e.elim (fun x => (h.yes x).trans le_sup_left) (fun x => (k.yes x).trans le_sup_right)
  no e := sup_le (h.no (not_or.mp e).1) (k.no (not_or.mp e).2)

theorem Marks.formula [DecidablePred p] (m : F.Marks a p)
    (h : V.Sub → G.R) (l : Legal h := by legal) :
    h a - h ⊥ + F.defect h a = Scale.sum (fun i => if p i then F.step h i else 0) := by
  have lp : Legal p := m.legal
  have e := F.telescope (fun u => h (u ⊓ a)) (by legal)
  rw [top_inf_eq,bot_inf_eq] at e
  rw [← e,defect]; focus_sum
  intro i
  rw [gap, ← inf_assoc, inf_of_le_left (F.pre_le_post i)]
  split
  · next k => rw [F.in_step (m.yes k),step]; ring
  · next k => rw [sup_of_le_left (F.outside (m.no k))]; ring

theorem Marks.dim [DecidablePred p] (m : F.Marks a p) :
    a.dim = Scale.sum (fun i => if p i then F.mass i else 0) := by
  simpa [mass] using m.formula Sub.dim

theorem Marks.le_iff (ma : F.Marks a p) (mb : F.Marks b q) :
    a ≤ b ↔ ∀ i, 0 < F.mass i → p i → q i := by
  classical
  refine ⟨fun h i w k => by_contra fun n =>
    w.ne' (F.cross_zero ((ma.yes k).trans (h.trans (mb.no n)))), ?_⟩
  intro h
  apply inf_eq_left.mp
  refine Sub.eq_of_le_of_dim_ge inf_le_left ?_
  have lp : Legal p := ma.legal; have lq : Legal q := mb.legal
  rw [ma.dim,(ma.inf mb).dim]; focus_sum
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with z|z
  · simp [← z]
  by_cases t : p i
  · simp [t,h i z t]
  · simp [t]

end Frame
end OAI.NumberTheory.RankCircuits.HX.Obj
