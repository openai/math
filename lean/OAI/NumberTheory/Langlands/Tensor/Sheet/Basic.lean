module

public import OAI.NumberTheory.Langlands.Tensor.SheetCore

/-! # Operations on countable scored sheets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Sheet

variable {X Y A B C D α β : Type}

def support (x : Sheet X A) : Finset X := x.shape.fmt.support
def values (x : Sheet X A) : Set A := Set.range x.val

def singleton (a : A) : Sheet X A := mk .triv (fun _ : Unit => a)
def map (x : Sheet X A) (f : A → B) : Sheet X B := mk x.shape (fun i => f (x.val i))
def place (x : Sheet X A) (f : X → Y) : Sheet Y A := mk (x.shape.map f) x.val
def shift (x : Sheet X A) (c : ℝ) : Sheet X A := mk (x.shape.shift c) x.val
def scale (x : Sheet X A) (c : ℝ) : Sheet X A := mk (x.shape.scale c) x.val
def zipWith (x : Sheet X A) (y : Sheet X B) (f : A → B → C) : Sheet X C :=
  mk (x.shape.prod y.shape) (fun i => f (x.val i.1) (y.val i.2))
def zip (x : Sheet X A) (y : Sheet X B) : Sheet X (A × B) := x.zipWith y Prod.mk

section
variable [Countable α] [Countable β] (s : SFormat X α) (v : α → A)

@[simp] theorem support_mk : (mk s v).support = s.fmt.support := by
  obtain ⟨e,h⟩ := rel (s := s) (v := v) rfl
  ext z
  rw [support, Format.mem_support, Format.mem_support]
  exact e.exists_congr fun _ => e.exists_congr fun _ => not_congr (h.fmt ..).symm

@[simp] theorem values_mk : (mk s v).values = Set.range v := by
  obtain ⟨e,h⟩ := rel (s := s) (v := v) rfl
  ext a
  exact e.exists_congr fun i => by rw [h.val]

@[simp] theorem map_mk (f : A → B) : (mk s v).map f = mk s (fun i => f (v i)) := by
  obtain ⟨e,h⟩ := rel (s := s) (v := v) rfl
  exact reindex e h.fmt h.score (fun _ => congrArg f (h.val _))

@[simp] theorem place_mk (f : X → Y) : (mk s v).place f = mk (s.map f) v := by
  obtain ⟨e,h⟩ := rel (s := s) (v := v) rfl
  unfold place
  refine reindex e ?_ h.score h.val
  simp only [SFormat.map_fmt, Format.map_eqAt, h.fmt, implies_true]

@[simp] theorem shift_mk (c : ℝ) : (mk s v).shift c = mk (s.shift c) v := by
  obtain ⟨e,h⟩ := rel (s := s) (v := v) rfl
  unfold shift
  exact reindex e h.fmt (fun i => congrArg (· + c) (h.score i)) h.val

@[simp] theorem scale_mk (c : ℝ) : (mk s v).scale c = mk (s.scale c) v := by
  obtain ⟨e,h⟩ := rel (s := s) (v := v) rfl
  unfold scale
  exact reindex e h.fmt (fun i => congrArg (c * ·) (h.score i)) h.val

@[simp] theorem zipWith_mk (t : SFormat X β) (w : β → B) (f : A → B → C) :
    (mk s v).zipWith (mk t w) f = mk (s.prod t) (fun i => f (v i.1) (w i.2)) := by
  obtain ⟨e,h⟩ := rel (s := s) (v := v) rfl
  obtain ⟨d,k⟩ := rel (s := t) (v := w) rfl
  unfold zipWith
  refine reindex (e.prodCongr d) (fun x i j => ?_) (fun i => ?_) (fun i => ?_)
  · exact and_congr (h.fmt x ..) (k.fmt x ..)
  · exact congrArg₂ (· + ·) (h.score _) (k.score _)
  · exact congrArg₂ f (h.val _) (k.val _)

@[simp] theorem zip_mk (t : SFormat X β) (w : β → B) :
    (mk s v).zip (mk t w) = mk (s.prod t) (fun i => (v i.1, w i.2)) :=
  zipWith_mk ..

end

@[simp] theorem map_id (x : Sheet X A) : x.map id = x := mk_out x

@[simp] theorem map_singleton (a : A) (f : A → B) :
    (singleton (X := X) a).map f = singleton (f a) :=
  map_mk ..

theorem map_map (x : Sheet X A) (f : A → B) (g : B → C) :
    (x.map f).map g = x.map (fun i => g (f i)) :=
  map_mk ..

theorem zipWith_congr (x : Sheet X A) (y : Sheet X B) {f g : A → B → C}
    (h : ∀ a ∈ x.values, ∀ b ∈ y.values, f a b = g a b) :
    x.zipWith y f = x.zipWith y g :=
  congrArg (mk _) (funext fun i => h _ ⟨i.1,rfl⟩ _ ⟨i.2,rfl⟩)

theorem map_congr (x : Sheet X A) {f g : A → B}
    (h : ∀ a ∈ x.values, f a = g a) :
    x.map f = x.map g :=
  congrArg (mk _) (funext fun i => h _ ⟨i,rfl⟩)

theorem zipWith_comm (x : Sheet X A) (y : Sheet X B) (f : A → B → C) :
    x.zipWith y f = y.zipWith x (fun b a => f a b) :=
  reindex (.prodComm ..) (fun _ _ _ => and_comm)
    (fun _ => add_comm ..) (fun _ => rfl)

theorem map_zipWith (x : Sheet X A) (y : Sheet X B) (f : A → B → C) (g : C → D) :
    (x.zipWith y f).map g = x.zipWith y (fun a b => g (f a b)) :=
  map_mk ..

theorem zipWith_map_left (x : Sheet X A) (y : Sheet X B) (f : A → C) (g : C → B → D) :
    (x.map f).zipWith y g = x.zipWith y (fun a b => g (f a) b) := by
  induction x using inductionOn
  induction y using inductionOn
  rw [map_mk, zipWith_mk, zipWith_mk]

theorem zipWith_map_right (x : Sheet X A) (y : Sheet X B) (f : B → C) (g : A → C → D) :
    x.zipWith (y.map f) g = x.zipWith y (fun a b => g a (f b)) := by
  rw [zipWith_comm, zipWith_map_left, zipWith_comm]

theorem zipWith_assoc_of {E F : Type} (x : Sheet X A) (y : Sheet X B) (z : Sheet X C)
    {f : A → B → D} {g : D → C → E} {f' : B → C → F} {g' : A → F → E}
    (h : ∀ a b c, g (f a b) c = g' a (f' b c)) :
    (x.zipWith y f).zipWith z g = x.zipWith (y.zipWith z f') g' := by
  induction x using inductionOn
  induction y using inductionOn
  induction z using inductionOn
  simp only [zipWith_mk]
  exact reindex (.prodAssoc ..) (fun _ _ _ => and_assoc.symm)
    (fun _ => (add_assoc ..).symm) (fun _ => (h ..).symm)

theorem zipWith_assoc (x : Sheet X A) (y : Sheet X B) (z : Sheet X C)
    (f : A → B → D) {E : Type} (g : D → C → E) :
    (x.zipWith y f).zipWith z g = x.zipWith (y.zip z) (fun a bc => g (f a bc.1) bc.2) :=
  zipWith_assoc_of x y z (fun _ _ _ => rfl)

@[simp] theorem zipWith_singleton (x : Sheet X A) (b : B) (f : A → B → C) :
    x.zipWith (singleton b) f = x.map (fun a => f a b) := by
  induction x using inductionOn
  rw [singleton, zipWith_mk, map_mk]
  exact reindex (.prodPUnit _) (fun _ _ _ => ⟨fun h => ⟨h,trivial⟩, fun h => h.1⟩)
    (fun _ => (add_zero _).symm) (fun _ => rfl)

@[simp] theorem singleton_zipWith (a : A) (y : Sheet X B) (f : A → B → C) :
    (singleton a).zipWith y f = y.map (f a) := by
  rw [zipWith_comm, zipWith_singleton]

instance [One A] : One (Sheet X A) := ⟨singleton 1⟩
instance [Mul A] : Mul (Sheet X A) := ⟨fun x y => x.zipWith y (· * ·)⟩

theorem one_def [One A] : (1 : Sheet X A) = singleton 1 := rfl
theorem mul_def [Mul A] (x y : Sheet X A) : x * y = x.zipWith y (· * ·) := rfl

@[simp] theorem mk_mul [Mul A] [Countable α] [Countable β]
    (s : SFormat X α) (v : α → A) (t : SFormat X β) (w : β → A) :
    mk s v * mk t w = mk (s.prod t) (fun i => v i.1 * w i.2) :=
  zipWith_mk ..

instance [Monoid A] : Monoid (Sheet X A) where
  mul_assoc x y z := zipWith_assoc_of x y z mul_assoc
  one_mul x := by
    rw [one_def, mul_def, singleton_zipWith]
    simpa only [one_mul] using! x.map_id
  mul_one x := by
    rw [one_def, mul_def, zipWith_singleton]
    simpa only [mul_one] using! x.map_id

instance [CommMonoid A] : CommMonoid (Sheet X A) where
  mul_comm x y := by
    rw [mul_def, mul_def, zipWith_comm]
    exact zipWith_congr _ _ (fun _ _ _ _ => mul_comm ..)

end OAI.NumberTheory.Langlands.Tensor.Sheet
