module

public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Construction.Tree

/-!
# Points

A point is a section on the tree: eventual data at test nodes
compatible with restriction. Equality of points is eventual
equality. To get covariance also for semilinear maps, the data
are graded by time t and required to be t-semilinear in the test
domain; then semilinear maps act by reindexing these components.
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage}

namespace Forest

variable (F : Forest s C)
variable {X Y Z : ObFam C}

abbrev Maps (X Y : ObFam C) := ∀ i, X i → Y i

def Semi (r : ℝ) (f : Maps X Y) : Prop :=
  ∀ i, (F.M i).Semi r (X i) (Y i) (f i)

theorem semi_zero (r : ℝ) (X Y : ObFam C) : F.Semi r (0 : Maps X Y) :=
  fun _ => Motion.as_src.mpr IsHom.zero

theorem semi_arrow (f : X.Arrow Y) : F.Semi 0 (fun i => (f i : X i → Y i)) :=
  fun i => (F.M i).zero.mpr (f i).isHom

def sections (X : ObFam C) : AddSubgroup (ℝ → ∀ a, F.DataAt X a) where
  carrier := {x | ∀ t, ∀ᶠ a in F.filter, F.Semi t (x t a) ∧ F.Compat (x t) a}
  zero_mem' t := Eventually.of_forall fun _ => ⟨F.semi_zero _ _ _, fun _ _ _ _ => rfl⟩
  add_mem' {x y} hx hy t := by
    filter_upwards [hx t, hy t] with a g h
    exact ⟨fun i => Motion.as_src.mpr
      ((Motion.as_src.mp (g.1 i)).add (Motion.as_src.mp (h.1 i))),
      fun k e i w => congrArg₂ (· + ·) (g.2 k e i w) (h.2 k e i w)⟩
  neg_mem' {x} hx t := (hx t).mono fun a h =>
    ⟨fun i => Motion.as_src.mpr (Motion.as_src.mp (h.1 i)).neg,
      fun k e i w => congrArg Neg.neg (h.2 k e i w)⟩

abbrev Repr (X : ObFam C) := ↥(F.sections X)

def inCut (U : X.Cuts) : AddSubgroup (F.Repr X) where
  carrier := {x | ∀ t, ∀ᶠ a in F.filter, ∀ i w, x.val t a i w ∈ U i}
  zero_mem' _ := Eventually.of_forall fun _ i _ => (U i).zero_mem
  add_mem' hx hy t := ((hx t).and (hy t)).mono fun _ h i w =>
    (U i).add_mem (h.1 i w) (h.2 i w)
  neg_mem' hx t := (hx t).mono fun _ h i w => (U i).neg_mem (h i w)

/-- The points group. -/
def Point (X : ObFam C) :=
  F.Repr X ⧸ F.inCut (fun _ => ⊥)

instance : AddCommGroup (F.Point X) := by unfold Point; infer_instance

def classOf : F.Repr X →+ F.Point X := QuotientAddGroup.mk' _

theorem classOf_surj : Function.Surjective (F.classOf (X := X)) :=
  QuotientAddGroup.mk'_surjective _

theorem classOf_eq_zero (x : F.Repr X) : F.classOf x = 0 ↔
    ∀ t, ∀ᶠ a in F.filter, ∀ i w, x.val t a i w = 0 :=
  QuotientAddGroup.eq_zero_iff x

theorem classOf_eq (x y : F.Repr X) : F.classOf x = F.classOf y ↔
    ∀ t, ∀ᶠ a in F.filter, ∀ i w, x.val t a i w = y.val t a i w := by
  rw [← sub_eq_zero, ← map_sub, classOf_eq_zero]
  simp [sub_eq_zero]

/-- Interpretation of a cut. -/
def cut (U : X.Cuts) : AddSubgroup (F.Point X) :=
  (F.inCut U).map F.classOf

theorem mem_cut {U : X.Cuts} {x : F.Repr X} :
    F.classOf x ∈ F.cut U ↔ ∀ t, ∀ᶠ a in F.filter, ∀ i w, x.val t a i w ∈ U i := by
  constructor
  · rintro ⟨y,hy,e⟩ t
    filter_upwards [hy t, (F.classOf_eq ..).mp e t] with a h k i w
    rw [← k]; exact h i w
  · exact fun h => ⟨_, h, rfl⟩

theorem cut_top (X : ObFam C) : F.cut (X := X) (fun _ => ⊤) = ⊤ := by
  ext x; obtain ⟨x,rfl⟩ := F.classOf_surj x; simp [mem_cut]

theorem cut_bot (X : ObFam C) : F.cut (X := X) (fun _ => ⊥) = ⊥ := by
  ext x; obtain ⟨x,rfl⟩ := F.classOf_surj x; simp [mem_cut, classOf_eq_zero]

theorem cut_inf (U V : X.Cuts) :
    F.cut (fun i => U i ⊓ V i) = F.cut U ⊓ F.cut V := by
  ext x; obtain ⟨x,rfl⟩ := F.classOf_surj x
  simp [mem_cut, forall_and, eventually_and]

theorem cut_mono {U V : X.Cuts} (h : ∀ i, U i ≤ V i) :
    F.cut U ≤ F.cut V := by
  rw [← inf_eq_left, ← cut_inf]
  exact congrArg F.cut (funext fun i => inf_eq_left.mpr (h i))

/-- Action on representatives. -/
def actRep (r : ℝ) (f : Maps X Y) (hf : F.Semi r f) : F.Repr X →+ F.Repr Y where
  toFun x := ⟨fun t a i w => f i (x.val (t-r) a i w), fun t => (x.property (t-r)).mono
    fun _ h => ⟨fun i => by simpa only [sub_add_cancel] using (F.M i).comp (h.1 i) (hf i),
      fun k e i w => congrArg (f i) (h.2 k e i w)⟩⟩
  map_zero' := Subtype.ext <| funext fun _ => funext fun _ => funext fun i => funext fun _ =>
    map_zero (⟨_, Motion.as_src.mp (hf i)⟩ : _ ⟶ₒ Y i)
  map_add' _ _ := Subtype.ext <| funext fun _ => funext fun _ => funext fun i => funext fun _ =>
    map_add (⟨_, Motion.as_src.mp (hf i)⟩ : _ ⟶ₒ Y i) _ _

theorem actRep_apply (r : ℝ) (f : Maps X Y) hf x t a i w :
    (F.actRep r f hf x).val t a i w = f i (x.val (t-r) a i w) := rfl

/-- Action of a semilinear map. -/
def act (r : ℝ) (f : Maps X Y) (hf : F.Semi r f) :
    F.Point X →+ F.Point Y :=
  QuotientAddGroup.lift _ (F.classOf.comp (F.actRep r f hf)) fun x hx =>
    (F.classOf_eq_zero _).mpr fun t => (hx (t-r)).mono fun _ h i w => by
      rw [actRep_apply, Cut.mem_bot.mp (h i w)]
      exact map_zero (⟨_, Motion.as_src.mp (hf i)⟩ : _ ⟶ₒ Y i)

theorem act_class (r : ℝ) (f : Maps X Y) hf x :
    F.act r f hf (F.classOf x) = F.classOf (F.actRep r f hf x) := rfl

theorem act_comp (r r' : ℝ) (f : Maps X Y) (hf : F.Semi r f)
    (g : Maps Y Z) (hg : F.Semi r' g) :
    (F.act r' g hg).comp (F.act r f hf) =
      F.act (r+r') (fun i x => g i (f i x)) (fun i => (F.M i).comp (hf i) (hg i)) := by
  ext x; obtain ⟨x,rfl⟩ := F.classOf_surj x
  simp [act_class, classOf_eq, actRep_apply, add_comm r r', ← sub_sub]

/-- Action of a morphism. -/
def map (f : X.Arrow Y) := F.act 0 _ (F.semi_arrow f)

theorem cut_comap (f : X.Arrow Y) (V : Y.Cuts) :
    F.cut (fun i => (f i).comap (V i)) = (F.cut V).comap (F.map f) := by
  ext x; obtain ⟨x,rfl⟩ := F.classOf_surj x
  simp [mem_cut, map, act_class, actRep_apply]

theorem map_id (X : ObFam C) :
    F.map (fun i => (X i).id) = AddMonoidHom.id _ := by
  ext x; obtain ⟨x,rfl⟩ := F.classOf_surj x
  simp [map, act_class, classOf_eq, actRep_apply]

theorem act_congr {r r' : ℝ} {f g : Maps X Y} {hf hg}
    (e : r = r') (e' : f = g) : F.act r f hf = F.act r' g hg := by
  subst r'; subst g; congr

theorem map_comp (g : Y.Arrow Z) (f : X.Arrow Y) :
    F.map (fun i => (g i).comp (f i)) = (F.map g).comp (F.map f) := by
  unfold map; rw [act_comp]; exact F.act_congr (zero_add _).symm rfl

theorem map_add_map (f g : X.Arrow Y) :
    F.map (fun i => f i + g i) = F.map f + F.map g := by
  ext x; obtain ⟨x,rfl⟩ := F.classOf_surj x
  rw [AddMonoidHom.add_apply, map, map, map, act_class, act_class, act_class,
    ← map_add, classOf_eq]
  exact fun _ => Eventually.of_forall fun _ _ _ => rfl

theorem map_zero_map (X Y : ObFam C) :
    F.map (X := X) (Y := Y) (fun _ => 0) = 0 := by
  simpa using (F.map_add_map (X := X) (Y := Y) (fun _ => 0) (fun _ => 0)).symm

theorem map_neg_map (f : X.Arrow Y) :
    F.map (fun i => - f i) = - F.map f := by
  rw [eq_neg_iff_add_eq_zero, ← map_add_map]; simp [map_zero_map]

theorem mem_cut_act (r : ℝ) (f : Maps X Y) hf {U : X.Cuts} {V : Y.Cuts}
    (h : ∀ i x, f i x ∈ V i ↔ x ∈ U i) (x : F.Point X) :
    F.act r f hf x ∈ F.cut V ↔ x ∈ F.cut U := by
  obtain ⟨x,rfl⟩ := F.classOf_surj x
  simp only [act_class, mem_cut, actRep_apply, h]
  exact ⟨fun h t => by simpa using h (t+r), fun h t => h _⟩

end Forest
end OAI.NumberTheory.ShaFiniteness.StagePortal
