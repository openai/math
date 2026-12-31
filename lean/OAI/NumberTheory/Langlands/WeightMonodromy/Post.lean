module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.SetTheory.Langlands.Few

/-!
# Arrays of label maps with boundedly many additivity errors

Auxiliary arrows for period bookkeeping. A `Post` X → Y pulls
labels Y → X, allowed to vary over samples, with FewAdd uniformly
in the sample index (on a large set). These are **not** strictly
linear, but evaluate into additive categories after a limit.

Coordinates aren't required to send 0 to 0!
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open SetTheory.Langlands

open Filter

variable {I : Type}

/-- A raw digit operation with few additive errors. Reversed. -/
structure Post (U : UFrame I) (A X Y : I → Type)
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] where
  val : ∀ i, A i → Y i → X i
  few : ∃ n, ∀ᶠ i in U.f, ∀ a, FewAdd n (val i a)

namespace Post

variable {U : UFrame I} {A B X Y Z : I → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]

instance : CoeFun (Post U A X Y) (fun _ => ∀ i, A i → Y i → X i) := ⟨val⟩

theorem val_injective : Function.Injective (val (U := U) (A := A) (X := X) (Y := Y)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

@[ext] theorem ext {f g : Post U A X Y}
    (h : ∀ i a x, f i a x = g i a x) : f = g :=
  val_injective (by funext i a x; exact h i a x)

def exact (f : ∀ i, A i → Y i → X i)
    (h : ∀ i a x y, f i a (x+y) = f i a x + f i a y) : Post U A X Y :=
  ⟨f, 1, .of_forall fun i a => FewAdd.one (h i a)⟩

instance : Zero (Post U A X Y) := ⟨exact (fun _ _ _ => 0) (by simp)⟩

instance : Add (Post U A X Y) where
  add f g := ⟨fun i a x => f i a x + g i a x, by
    obtain ⟨m,hf⟩ := f.few
    obtain ⟨n,hg⟩ := g.few
    exact ⟨_, (hf.and hg).mono fun _ h a => (h.1 a).add (h.2 a)⟩⟩

instance : Neg (Post U A X Y) where
  neg f := ⟨fun i a x => -f i a x, by
    obtain ⟨m,hf⟩ := f.few
    exact ⟨_, hf.mono fun _ h a => (h a).neg⟩⟩

@[simp] theorem zero_apply (i a x) : (0 : Post U A X Y) i a x = 0 := rfl
@[simp] theorem add_apply (f g : Post U A X Y) (i a x) : (f+g) i a x = f i a x + g i a x := rfl
@[simp] theorem neg_apply (f : Post U A X Y) (i a x) : (-f) i a x = -f i a x := rfl

instance : AddCommGroup (Post U A X Y) where
  add_assoc := by intros; ext; exact add_assoc _ _ _
  zero_add := by intros; ext; exact zero_add _
  add_zero := by intros; ext; exact add_zero _
  add_comm := by intros; ext; exact add_comm _ _
  neg_add_cancel := by intros; ext; exact neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem sub_apply (f g : Post U A X Y) (i a x) : (f-g) i a x = f i a x - g i a x := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

def app (i : I) (a : A i) (x : Y i) : Post U A X Y →+ X i :=
  ⟨⟨fun f => f i a x, rfl⟩, fun _ _ => rfl⟩

@[simp] theorem sum_apply {ι} (s : Finset ι) (f : ι → Post U A X Y) (i a x) :
    (∑ j ∈ s, f j) i a x = ∑ j ∈ s, f j i a x :=
  map_sum (app i a x) f s

instance : One (Post U A X X) := ⟨exact (fun _ _ x => x) (by intros; rfl)⟩

@[simp] theorem one_apply (i a x) : (1 : Post U A X X) i a x = x := rfl

def mul (f : Post U A Y Z) (g : Post U A X Y) : Post U A X Z :=
  ⟨fun i a x => g i a (f i a x), by
    obtain ⟨m,hf⟩ := f.few
    obtain ⟨n,hg⟩ := g.few
    exact ⟨_, (hf.and hg).mono fun _ h a => (h.2 a).comp (h.1 a)⟩⟩

@[simp] theorem mul_apply (f : Post U A Y Z) (g : Post U A X Y) (i a x) :
    f.mul g i a x = g i a (f i a x) := rfl

def pre (g : ∀ i, B i → A i) : Post U A X Y →+ Post U B X Y where
  toFun f := ⟨fun i b => f i (g i b), by
    obtain ⟨m,hf⟩ := f.few
    exact ⟨_, hf.mono fun _ h b => h (g _ b)⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem pre_apply (f : Post U A X Y) (g : ∀ i, B i → A i) (i b x) :
    pre g f i b x = f i (g i b) x := rfl

def Small (f : Post U A X Y) : Prop :=
  ∃ n, ∀ᶠ i in U.f, ∀ a, Few n (f i a)

def Static (f : Post U A X Y) : Prop :=
  ∀ i a b x, f i a x = f i b x

theorem Static.zero : Static (0 : Post U A X Y) := by intros i a b x; rfl
theorem Static.one : Static (1 : Post U A X X) := by intros i a b x; rfl

theorem Static.add {f g : Post U A X Y} (hf : f.Static) (hg : g.Static) : (f+g).Static :=
  fun _ _ _ _ => congrArg₂ (· + ·) (hf ..) (hg ..)
theorem Static.neg {f : Post U A X Y} (hf : f.Static) : (-f).Static :=
  fun _ _ _ _ => congrArg Neg.neg (hf ..)
theorem Static.sub {f g : Post U A X Y} (hf : f.Static) (hg : g.Static) : (f-g).Static :=
  hf.add hg.neg

theorem Static.sum {ι} {s : Finset ι} {f : ι → Post U A X Y} (h : ∀ i ∈ s, (f i).Static) :
    (∑ i ∈ s, f i).Static :=
  Finset.sum_induction _ _ (fun _ _ => Static.add) Static.zero h

theorem Static.mul {f : Post U A Y Z} {g : Post U A X Y} (hf : f.Static) (hg : g.Static) :
    (f.mul g).Static := by
  intro i a b x; rw [mul_apply, mul_apply, hg i a b, hf i a b]

end Post
end OAI.NumberTheory.Langlands.WeightMonodromy
