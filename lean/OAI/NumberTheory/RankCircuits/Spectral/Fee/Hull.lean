/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Prox
public import OAI.NumberTheory.RankCircuits.Tally.NSA

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Pt

open NSA Tally

set_option synthInstance.maxSize 1024

variable {G : Scale} {A : Arena G} {V : A.Obj}

lemma bounded_family {P : Probe} (v : P → A.Obj) (I : P → NSA.Obj.{0})
    [∀ p, G.Small (I p)] (X : ∀ p, I p → (v p).Pt) (lv : Legal v) (lI : Legal I) (lX : Legal X) :
    ∃ b, 0 ≤ b ∧ ∀ p i, (X p i).box b := by
  obtain ⟨I,rfl⟩ := lI.internal
  obtain ⟨b,pos,h⟩ := bounded
    (x := fun y : ISigma I => X (ISigma.fst y) (ISigma.snd y))
    (by legal) (by legal)
  exact ⟨b,pos, fun p i => by
    rw [← ISigma.apply_mk (fun p i => (X p i).box b) p i]
    exact h _⟩

lemma box.sup {X Y : V.Pt} {a} (hx : X.box a) (hy : Y.box a) :
    (X ⊔ Y).box a := ⟨hx.1.trans le_sup_left,sup_le hx.2 hy.2⟩

lemma box.inf {X Y : V.Pt} {a} (hx : X.box a) (hy : Y.box a) :
    (X ⊓ Y).box a := ⟨le_inf hx.1 hy.1,inf_le_left.trans hx.2⟩

variable {I : NSA.Obj.{0}} [G.Small I] [Nonempty I]

/- Generic penalty argument: individually fixing a defect of amount u,
losing that same amount on the objective, not disturbing other terms. -/
omit [Nonempty I] in
private lemma exact_penalty (t : V.Pt → G.R) (k : I → V.Pt → G.R)
    (lk : Legal k) (nn : ∀ i X, 0 ≤ k i X) {b} {X : V.Pt}
    (h : ∀ Y : V.Pt, Y.box b →
      t X + 2 * Scale.sum (fun i => k i X) ≤ t Y + 2 * Scale.sum (fun i => k i Y))
    (fix : ∀ i, ∃ Y : V.Pt, Y.box b ∧ t Y - t X ≤ k i X ∧
      k i Y = 0 ∧ ∀ j, k j Y ≤ k j X) :
    (∀ i, k i X = 0) ∧ (∀ Y : V.Pt, Y.box b → (∀ i, k i Y = 0) → t X ≤ t Y) := by
  constructor
  · intro i
    obtain ⟨Y,by',loss,z,d⟩ := fix i
    have a := Scale.single_le_sum (f := fun j => k j X - k j Y) (by legal)
      (fun j => sub_nonneg.mpr (d j)) i
    atom_sum at a
    cash [h Y by', nn i X]
  · intro Y hy z
    have a : Scale.sum (fun i => k i Y) ≤ Scale.sum (fun i => k i X) := by
      focus_sum; intro i; rw [z]; exact nn ..
    cash [h Y hy]

variable [A.BoxCompact]

private lemma hull_many {P : Probe} (v : P → A.Obj) (J : P → NSA.Obj.{0})
    [∀ p, G.Small (J p)] [∀ p, Nonempty (J p)]
    (x : ∀ p, J p → (v p).Pt) (lv : Legal v) (lJ : Legal J) (lx : Legal x) :
    ∃ X : ∀ p, (v p).Pt, Legal X ∧ ∀ p, IsLUB (Set.range (x p)) (X p) := by
  obtain ⟨b,pos,box⟩ := bounded_family v J x lv lJ lx
  obtain ⟨X,lX,h⟩ := (BoxStock.box v b lv pos).stocked.min
    (fun p Y => tr Y.val + 2 * Scale.sum (fun i => (x p i).owe Y 0)) (by rich)
  refine ⟨fun p => X p, by legal, fun p => ?_⟩
  let k (i) (Y : (v p).Pt) := (x p i).owe Y 0
  obtain ⟨upper,best⟩ := exact_penalty tr k (by unfold k; legal)
    (fun _ _ => owe_nonneg ..) (fun Y e => h p ⟨Y,e⟩)
    (fun i => ⟨x p i ⊔ (X p).val, (box p i).sup (X p).property,
      by simp [k, owe_eq],
      by simp [k],
      fun j => owe_antitone _ _ _ le_sup_right _⟩)
  simp only [k, owe_eq_zero, shift_zero] at upper best
  refine ⟨Set.forall_mem_range.mpr upper, fun Y hy => ?_⟩
  have both (i) : x p i ≤ Y ⊓ (X p).val :=
    le_inf (hy ⟨i,rfl⟩) (upper i)
  obtain ⟨i⟩ := (inferInstance : Nonempty (J p))
  have e := best _ ⟨(box p i).1.trans (both i),inf_le_right.trans (X p).property.2⟩ both
  exact (eq_of_le_of_tr_ge inf_le_right e).ge.trans inf_le_left

/-- Small nonempty join. -/
def hull {J : NSA.Obj.{0}} [G.Small J] [Nonempty J] (x : J → V.Pt) : V.Pt :=
  Classical.epsilon (IsLUB (Set.range x))

lemma hull_spec {x : I → V.Pt} (lx : Legal x) :
    IsLUB (Set.range x) (hull x) := by
  apply Classical.epsilon_spec
  obtain ⟨_,_,h⟩ := hull_many (P := ⟨fixed PUnit,inferInstance⟩) (fun _ => V)
    (fun _ => I) (fun _ => x) (by legal) (by legal) (by legal)
  exact ⟨_, h (std PUnit.unit)⟩

@[legal] lemma legal_hull : Legal (@hull _ A) := by
  legal_intro P v hv J hJ s _hs ne _hn x hx
  obtain ⟨X,lX,h⟩ := hull_many v J x (by legal) (by legal) (by legal)
  rw [show (fun p => hull (x p)) = X from
    funext fun p => (hull_spec (hx.legal p)).unique (h p)]
  legal

lemma hull_iff {x : I → V.Pt} (lx : Legal x) {Y} : hull x ≤ Y ↔ ∀ i, x i ≤ Y :=
  ⟨fun h i => ((hull_spec lx).1 ⟨i,rfl⟩).trans h,
    fun h => (hull_spec lx).2 (Set.forall_mem_range.mpr h)⟩

lemma le_hull {x : I → V.Pt} (lx : Legal x) (i : I) : x i ≤ hull x :=
  (hull_spec lx).1 ⟨_,rfl⟩

private lemma core_many {P : Probe} (v : P → A.Obj) (J : P → NSA.Obj.{0})
    [∀ p, G.Small (J p)] [∀ p, Nonempty (J p)]
    (x : ∀ p, J p → (v p).Pt) (lv : Legal v) (lJ : Legal J) (lx : Legal x) :
    ∃ X : ∀ p, (v p).Pt, Legal X ∧ ∀ p, IsGLB (Set.range (x p)) (X p) := by
  obtain ⟨b,pos,box⟩ := bounded_family v J x lv lJ lx
  obtain ⟨X,lX,h⟩ := (BoxStock.box v b lv pos).stocked.min
    (fun p Y => -tr Y.val + 2 * Scale.sum (fun i => Y.val.owe (x p i) 0)) (by rich)
  refine ⟨fun p => X p, by legal, fun p => ?_⟩
  let k (i) (Y : (v p).Pt) := Y.owe (x p i) 0
  obtain ⟨lower,best⟩ := exact_penalty (fun Y => -tr Y) k (by unfold k; legal)
    (fun _ _ => owe_nonneg ..) (fun Y e => h p ⟨Y,e⟩)
    (fun i => ⟨x p i ⊓ (X p).val, (box p i).inf (X p).property,
      by unfold k; flat (x p i) (X p).val; cash,
      by simp [k],
      fun j => owe_mono _ _ _ _ inf_le_right le_rfl le_rfl⟩)
  simp only [k, owe_eq_zero, shift_zero] at lower best
  refine ⟨Set.forall_mem_range.mpr lower, fun Y hy => ?_⟩
  have both (i) : Y ⊔ (X p).val ≤ x p i :=
    sup_le (hy ⟨i,rfl⟩) (lower i)
  obtain ⟨i⟩ := (inferInstance : Nonempty (J p))
  have e := best _ ⟨(X p).property.1.trans le_sup_right,(both i).trans (box p i).2⟩ both
  exact le_sup_left.trans (eq_of_le_of_tr_ge le_sup_right (neg_le_neg_iff.mp e)).ge

/-- Small nonempty meet. -/
def core {J : NSA.Obj.{0}} [G.Small J] [Nonempty J] (x : J → V.Pt) : V.Pt :=
  Classical.epsilon (IsGLB (Set.range x))

lemma core_spec {x : I → V.Pt} (lx : Legal x) :
    IsGLB (Set.range x) (core x) := by
  apply Classical.epsilon_spec
  obtain ⟨_,_,h⟩ := core_many (P := ⟨fixed PUnit,inferInstance⟩) (fun _ => V)
    (fun _ => I) (fun _ => x) (by legal) (by legal) (by legal)
  exact ⟨_, h (std PUnit.unit)⟩

@[legal] lemma legal_core : Legal (@core _ A) := by
  legal_intro P v hv J hJ s _hs ne _hn x hx
  obtain ⟨X,lX,h⟩ := core_many v J x (by legal) (by legal) (by legal)
  rw [show (fun p => core (x p)) = X from
    funext fun p => (core_spec (hx.legal p)).unique (h p)]
  legal

lemma core_iff {x : I → V.Pt} (lx : Legal x) {Y} : Y ≤ core x ↔ ∀ i, Y ≤ x i :=
  ⟨fun h i => h.trans ((core_spec lx).1 ⟨i,rfl⟩),
    fun h => (core_spec lx).2 (Set.forall_mem_range.mpr h)⟩

lemma core_le {x : I → V.Pt} (lx : Legal x) (i : I) : core x ≤ x i :=
  (core_spec lx).1 ⟨_,rfl⟩

lemma hull_box {x : I → V.Pt} (lx : Legal x) {b} (h : ∀ i, (x i).box b) :
    (hull x).box b := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact ⟨(h i).1.trans (le_hull lx i), (hull_iff lx).mpr fun j => (h j).2⟩

lemma core_box {x : I → V.Pt} (lx : Legal x) {b} (h : ∀ i, (x i).box b) :
    (core x).box b := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact ⟨(core_iff lx).mpr (fun j => (h j).1), (core_le lx i).trans (h i).2⟩

variable {B : Arena G} [B.BoxCompact] {W : B.Obj}

lemma map_hull {x : I → V.Pt} (lx : Legal x) (j : V.Iso W) :
    j (hull x) = hull (fun i => j (x i)) := by
  apply eq_of_forall_ge_iff
  intro Y
  obtain ⟨Z,rfl⟩ := j.bijective.2 Y
  rw [j.le_iff,hull_iff lx,hull_iff (by legal)]
  simp

lemma map_core {x : I → V.Pt} (lx : Legal x) (j : V.Iso W) :
    j (core x) = core (fun i => j (x i)) := by
  apply eq_of_forall_le_iff
  intro Y
  obtain ⟨Z,rfl⟩ := j.bijective.2 Y
  rw [j.le_iff,core_iff lx,core_iff (by legal)]
  simp

end OAI.NumberTheory.RankCircuits.Arena.Pt
