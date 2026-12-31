module

public import OAI.Probability.Langlands.Amal.EnvTensor
public import OAI.Probability.Langlands.Amal.Slots
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Independent copies
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ

namespace Env

variable {T U : Env (Slots Λ ℕ) A} {s t : Set ℕ} {i : ℕ}

def Uses (T : Env S A) (s : Set ℕ) : Prop :=
  ∀ ⦃x y : S⦄, (∀ i ∈ s, x.row i = y.row i) → T.act x = T.act y

theorem uses_univ (T : Env S A) : T.Uses Set.univ :=
  fun _ _ h => congrArg _ (Slots.ext (fun i => h i trivial))

theorem Uses.mono (h : T.Uses s) (st : s ⊆ t) : T.Uses t :=
  fun _ _ he => h fun i hi => he i (st hi)

theorem Uses.outside (h : T.Uses s) {x : S} (hx : Disjoint x.colors s) :
    T.act x = aid _ :=
  (h (y := 1) (fun _ hi => row_out (Set.disjoint_right.mp hx hi))).trans T.one

variable [Tensor A]
variable {R : Env (Rotor Λ) A}

theorem Uses.tensor (h : T.Uses s) (g : U.Uses s) : (T.tensor U).Uses s := by
  intro x y he
  simp [h he,g he]

def Peel (R : Env Rtr A) (i : ℕ) (T : Env S A) : Prop :=
  ∃ U : Env S A, U.Uses {k | k ≠ i} ∧ T.Like (U.tensor (R.pull (Slots.project i)))

theorem Peel.like (h : Peel R i T) (l : U.Like T) : Peel R i U := by
  obtain ⟨V,w,e⟩ := h; exact ⟨V,w,l.trans e⟩

theorem Peel.second (h : Peel R i T) (u : U.Uses {k | k ≠ i}) :
    Peel R i (U.tensor T) := by
  obtain ⟨V,w,e⟩ := h
  exact ⟨_,u.tensor w,((Like.refl U).tensor e).trans (like_assoc ..).symm⟩

theorem Peel.pull (h : Peel R i T) (f : S →* S) {j : ℕ}
    (get : ∀ x, (f x).row i = x.row j)
    (away : ∀ x y : S, (∀ k ≠ j, x.row k = y.row k) → ∀ k ≠ i, (f x).row k = (f y).row k) :
    Peel R j (T.pull f) := by
  obtain ⟨U,w,α,e⟩ := h
  refine ⟨U.pull f,fun _ _ he => w (away _ _ he),α,fun x => ?_⟩
  simpa [get] using e (f x)

theorem Peel.read (h : Peel R i T) (f : ℕ ↪ ℕ) :
    Peel R (f i) (T.pull (Slots.read f)) :=
  h.pull _ (fun _ => rfl) fun _ _ he _ ne => he _ (fun h => ne (f.injective h))

theorem Peel.color {f : ℕ ↪ ℕ} (h : Peel R (f i) T) :
    Peel R i (T.pull (Slots.color f)) := by
  apply h.pull _ (fun x => row_color f x i)
  intro x y he k ne
  by_cases hk : k ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hk
    rw [row_color,row_color,he j (ne ∘ congrArg f)]
  rw [row_out_color _ _ hk,row_out_color _ _ hk]

theorem peel_itself (R : Env Rtr A) (i : ℕ) : Peel R i (R.pull (Slots.project i)) :=
  ⟨_,fun _ _ _ => rfl,(like_lunit _).symm⟩

variable [Abel A] [Measured A]

structure IID (R : Env Rtr A) (s : Set ℕ) (T : Env S A) : Prop where
  base : R.mass = 1
  norm : T.mass = 1
  uses : T.Uses s
  peel : ∀ i ∈ s, Peel R i T

theorem iid_idle (hr : R.mass = 1) (X : A) (hx : len A X = 1) :
    IID R ∅ (idle S X) :=
  ⟨hr,hx,fun _ _ _ => rfl,by simp⟩

theorem iid_project (hr : R.mass = 1) (i) :
    IID R {i} (R.pull (Slots.project i)) where
  base := hr
  norm := hr
  uses _ _ he := congrArg R.act (he i rfl)
  peel := by rintro _ rfl; exact peel_itself ..

theorem IID.read (h : IID R Set.univ T) (f : ℕ ↪ ℕ) :
    IID R (Set.range f) (T.pull (Slots.read f)) where
  base := h.base
  norm := h.norm
  uses _ _ he := congrArg T.act (Slots.ext (fun i => he (f i) ⟨i,rfl⟩))
  peel := by rintro _ ⟨i,rfl⟩; exact (h.peel i trivial).read f

theorem IID.color (h : IID R Set.univ T) (f : ℕ ↪ ℕ) :
    IID R Set.univ (T.pull (Slots.color f)) where
  base := h.base
  norm := h.norm
  uses := uses_univ _
  peel _ _ := (h.peel _ trivial).color

theorem IID.tensor [TensorMeasured A] (h : IID R s T) (g : IID R t U) (d : Disjoint s t) :
    IID R (s ∪ t) (T.tensor U) where
  base := h.base
  norm := by simp [h.norm,g.norm]
  uses := (h.uses.mono Set.subset_union_left).tensor (g.uses.mono Set.subset_union_right)
  peel := by
    rintro i (hi|hi)
    · apply Peel.like _ (like_braid ..)
      exact (h.peel i hi).second (g.uses.mono fun _ hk he =>
        Set.disjoint_left.mp d hi (he ▸ hk))
    · exact (g.peel i hi).second (h.uses.mono fun _ hk he =>
        Set.disjoint_right.mp d hi (he ▸ hk))

end Env

namespace Slots

def delete (i : ℕ) : S →* S where
  toFun x := ⟨fun k => if k = i then 1 else x.row k, mk_fin x.finite (by
    intro k hk; simp [row_out hk])⟩
  map_one' := Slots.ext fun _ => by simp
  map_mul' _ _ := Slots.ext fun k => by by_cases k = i <;> simp [*]

@[simp] theorem row_delete (i) (x : S) (k) :
    (delete i x).row k = if k = i then 1 else x.row k := rfl

theorem colors_mul (x y : S) : (x*y).colors ⊆ x.colors ∪ y.colors :=
  colors_subset.mpr fun _ h => by rw [row_mul, row_out (mt Or.inl h), row_out (mt Or.inr h),
    mul_one]

@[simp] theorem colors_one : (1:S).colors = ∅ := by simp [colors]

theorem colors_color_range {κ : Type} (f : κ ↪ ℕ) (x : Slots Λ κ) :
    (color f x).colors ⊆ Set.range f :=
  colors_subset.mpr fun _ hk => row_out_color _ _ hk

end Slots

variable {s t : Set ℕ} {X Y Z : A}

inductive Colors (s : Set ℕ) : Arr S X Y → Prop
 | atom {x} (h : x.colors ⊆ s) (a) : Colors s (atom x a)
 | add {f g} (h : Colors s f) (h' : Colors s g) : Colors s (f+g)

variable {f : Arr (Slots Λ ℕ) X Y}

theorem Colors.mono (h : Colors s f) (hs : s ⊆ t) : Colors t f := by
  induction h with
  | atom h => exact .atom (h.trans hs) _
  | add _ _ h g => exact .add h g

theorem colors_univ (f : Arr S X Y) : Colors Set.univ f := by
  induction f using Alg.ind with
  | atom => exact .atom (Set.subset_univ _) _
  | add _ _ h g => exact .add h g

theorem Colors.finite (h : Colors s f) : ∃ t ⊆ s, t.Finite ∧ Colors t f := by
  induction h with
  | @atom x h => exact ⟨_,h,x.finite,.atom le_rfl _⟩
  | add _ _ h g =>
    obtain ⟨_,a,b,c⟩ := h
    obtain ⟨_,d,e,f⟩ := g
    exact ⟨_,Set.union_subset a d,b.union e,
      .add (c.mono Set.subset_union_left) (f.mono Set.subset_union_right)⟩

theorem Colors.empty (h : Colors ∅ f) : ∃ a, f = Alg.atom 1 a := by
  induction h with
  | @atom x h =>
    have he : x = 1 := Slots.ext fun i => colors_subset.mp h i id
    rw [he]; exact ⟨_,rfl⟩
  | add _ _ h g =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := g
    exact ⟨a+b,(atom_add ..).symm⟩

theorem colors_aid : Colors s (aid (Alg.obj S X)) :=
  .atom (by simp) _

theorem Colors.seq (h : Colors s f) {g : Arr S Y Z} (k : Colors s g) :
    Colors s (f ≫ₐ g) := by
  induction h with
  | add _ _ h g => rw [Mor.add_seq]; exact .add h g
  | atom h =>
    induction k with
    | add _ _ h g => rw [Mor.seq_add]; exact .add h g
    | atom k => rw [atom_seq]; exact .atom ((colors_mul ..).trans (Set.union_subset h k)) _

theorem colors_push {E : Type} [Monoid E] (p : E →* S) (hp : ∀ x, (p x).colors ⊆ s)
    (f : Arr E X Y) : Colors s (push p f) := by
  induction f using Alg.ind with
  | atom => rw [push_atom]; exact .atom (hp _) _
  | add _ _ h g => rw [push_add]; exact .add h g

variable [Tensor A]

theorem Colors.fold (h : Colors s f) (i : ℕ) (U : Env S A) :
    Colors (s \ {i}) (U.fold (delete i) f) := by
  induction h with
  | add _ _ h g => rw [Env.fold_add]; exact .add h g
  | atom h =>
    rw [Env.fold_atom]
    refine .atom (colors_subset.mpr fun k hk => ?_) _
    rw [row_delete]
    split
    · rfl
    · next ne => exact colors_subset.mp h _ fun hm => hk ⟨hm,ne⟩

namespace Env

variable {T U : Env (Slots Λ ℕ) A} {i : ℕ} {R : Env (Rotor Λ) A}
variable [Abel A] [Measured A] [TensorMeasured A]

theorem Peel.rk (h : Peel R i T) (hr : R.mass = 1) (f : Arr S X Y) :
    T.rk (.self A) f =
      T.rk (.self A) ((R.pull (Slots.project i)).fold (delete i) f) := by
  obtain ⟨U,w,e⟩ := h
  let V := R.pull (Slots.project i)
  let I := idle S R.obj
  have l : (T.pull (delete i)).Like (I.tensor U) := by
    refine (e.pull _).trans (Like.trans ?_ (like_braid ..))
    refine ⟨.refl _,fun x => ?_⟩
    have hu : U.act (delete i x) = U.act x := w (fun _ hk => by rw [row_delete,ite_eq_right hk])
    simp [I,hu]
  have ll : ((T.pull (delete i)).tensor V).Like (T.left R.obj) :=
    (l.tensor (.refl _)).trans ((like_assoc ..).trans ((Like.refl I).tensor e.symm))
  rw [rk_fold]
  change _ = ((T.pull (delete i)).tensor V).rk (.self A) f
  rw [ll.rk (W := .self A), rk_left, show len (World.self A).B R.obj = 1 from hr, one_mul]

theorem IID.rk {s t v : Set ℕ} (h : IID R s T) (g : IID R t U)
    (vs : v ⊆ s) (vt : v ⊆ t) (c : Colors v f) :
    T.rk (.self A) f = U.rk (.self A) f := by
  obtain ⟨w,wv,hw,cw⟩ := c.finite
  clear c
  induction w, hw using Set.Finite.induction_on generalizing X Y with
  | empty =>
    obtain ⟨a,rfl⟩ := cw.empty
    rw [rk_coeff,rk_coeff,h.norm,g.norm]
  | @insert i w hi _ ih =>
    have iv := wv (Set.mem_insert i w)
    rw [(h.peel i (vs iv)).rk h.base, (g.peel i (vt iv)).rk g.base]
    apply ih ((Set.subset_insert _ _).trans wv)
    apply (cw.fold ..).mono
    rintro _ ⟨(rfl|m),n⟩
    · exact (n rfl).elim
    · exact m

theorem IID.rk_full (h : IID R s T) (g : IID R Set.univ U) (c : Colors s f) :
    T.rk (.self A) f = U.rk (.self A) f :=
  h.rk g le_rfl (Set.subset_univ _) c

theorem IID.rk_color (h : IID R Set.univ T) (e : ℕ ↪ ℕ) (f : Arr S X Y) :
    T.rk (.self A) (push (Slots.color e) f) = T.rk (.self A) f := by
  rw [rk_push]
  exact (h.color e).rk_full h (colors_univ f)

theorem IID.rk_single (h : IID R Set.univ T) (i : ℕ) (f : Arr Rtr X Y) :
    T.rk (.self A) (push (single i) f) = R.rk (.self A) f := by
  rw [← (iid_project h.base i).rk_full h (colors_push _ ?_ f), rk_push]
  · apply Like.rk
    exact ⟨.refl _,fun _ => by simp⟩
  · exact fun x => colors_subset.mpr fun _ hk => row_single_ne hk _

end Env

end OAI.Probability.Langlands.Amal
