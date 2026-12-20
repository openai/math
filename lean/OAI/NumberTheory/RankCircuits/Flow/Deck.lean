module

public import OAI.NumberTheory.RankCircuits.Flow.Raw

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

structure Var (F : Flow) (A : Type) where
  ctx : F.Ctx
  start : ctx.I → ℝ
  signal : ctx.Ω → A

variable {F : Flow} {A B C D : Type}


inductive Var.Rel : Var F A → Var F A → Prop
  | reindex {c c' : F.Ctx} {s s' f f'}
      (a : c.I ≃ c'.I) (b : c.Ω ≃ c'.Ω)
      (ha : ∀ i, c.desk i = c'.desk (a i))
      (hb : ∀ i x, cast (congrArg F.Sym (ha i)) (c.sym i x) = c'.sym (a i) (b x))
      (hs : ∀ i, s i = s' (a i))
      (hf : ∀ x, f x = f' (b x)) : Rel ⟨c, s, f⟩ ⟨c', s', f'⟩
  | drop (c c' : F.Ctx) (s s') (f : c.Ω → A) :
      Rel ⟨c.prod c', Sum.elim s s', f ∘ Prod.fst⟩ ⟨c, s, f⟩

def Deck (F : Flow) (A : Type) := Quot (@Var.Rel F A)

namespace Deck

def mk (c : F.Ctx) (s : c.I → ℝ) (f : c.Ω → A) : Deck F A := Quot.mk _ ⟨c, s, f⟩

@[elab_as_elim]
theorem induction {motive : Deck F A → Prop}
    (x : Deck F A) (mk : ∀ c s f, motive (mk c s f)) : motive x :=
  Quot.ind (fun _ ↦ mk ..) x

theorem exists_mk (x : Deck F A) : ∃ c s f, mk c s f = x := by
  induction x using induction
  exact ⟨_, _, _, rfl⟩

variable (c c' c'' : F.Ctx)

theorem reindex {s s'} {f : c.Ω → A} {f'}
    (a : c.I ≃ c'.I) (b : c.Ω ≃ c'.Ω)
    (ha : ∀ i, c.desk i = c'.desk (a i))
    (hb : ∀ i x, cast (congrArg F.Sym (ha i)) (c.sym i x) = c'.sym (a i) (b x))
    (hs : ∀ i, s i = s' (a i))
    (hf : ∀ x, f x = f' (b x)) :
    mk c s f = mk c' s' f' :=
  Quot.sound (.reindex a b ha hb hs hf)

theorem swap (s s') (f : (c.prod c').Ω → A) :
    mk (c.prod c') (Sum.elim s s') f =
    mk (c'.prod c) (Sum.elim s' s) (fun p ↦ f (p.2, p.1)) :=
  reindex _ _ (Equiv.sumComm ..) (Equiv.prodComm ..)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) _ <;> rfl)
    (by rintro (_ | _) <;> rfl) (fun _ ↦ rfl)

theorem assoc (s s' s'') (f : (c.prod (c'.prod c'')).Ω → A) :
    mk ((c.prod c').prod c'') (Sum.elim (Sum.elim s s') s'')
        (fun p ↦ f (p.1.1, p.1.2, p.2)) =
    mk (c.prod (c'.prod c'')) (Sum.elim s (Sum.elim s' s'')) f :=
  reindex _ _ (Equiv.sumAssoc ..) (Equiv.prodAssoc ..)
    (by rintro ((_ | _)|_) <;> rfl) (by rintro ((_ | _)|_) _ <;> rfl)
    (by rintro ((_ | _)|_) <;> rfl) (fun _ ↦ rfl)

theorem fst (s s') (f : c.Ω → A) :
    mk (c.prod c') (Sum.elim s s') (fun p ↦ f p.1) =
    mk c s f :=
  Quot.sound (.drop ..)

theorem snd (s s') (f : c'.Ω → A) :
    mk (c.prod c') (Sum.elim s s') (fun p ↦ f p.2) =
    mk c' s' f := by
  rw [swap]
  exact fst c' c s' s f

/-! Operations -/

def push (x : Deck F A) (g : A → B) : Deck F B :=
  Quot.lift (fun v ↦ mk v.ctx v.start (g ∘ v.signal)) (by
    intro v w h
    cases h with
    | reindex a b ha hb hs hf =>
      exact reindex _ _ a b ha hb hs (fun x ↦ congrArg g (hf x))
    | drop d d' s s' f => exact fst d d' s s' (g ∘ f)) x

def retime (x : Deck F A) (h : ℝ → ℝ) : Deck F A :=
  Quot.lift (fun v ↦ mk v.ctx (h ∘ v.start) v.signal) (by
    intro v w e
    cases e with
    | reindex a b ha hb hs hf =>
      exact reindex _ _ a b ha hb (fun i ↦ congrArg h (hs i)) hf
    | drop d d' s s' f =>
      dsimp
      rw [show h ∘ Sum.elim s s' = Sum.elim (h ∘ s) (h ∘ s') by
        funext i; cases i <;> rfl]
      exact fst ..) x

def merge (g : A → B → C) (v : Var F A) (w : Var F B) :=
  mk (v.ctx.prod w.ctx) (Sum.elim v.start w.start)
    (fun p ↦ g (v.signal p.1) (w.signal p.2))

theorem merge_swap (g : A → B → C) (v : Var F A) (w : Var F B) :
    merge g v w = merge (fun y x ↦ g x y) w v := by
  rw [merge, swap]; rfl

theorem merge_congr (g : A → B → C) (v : Var F A) (w w' : Var F B)
    (h : w.Rel w') : merge g v w = merge g v w' := by
  unfold merge
  cases h with
  | reindex a b ha hb hs hf =>
    refine reindex _ _ ((Equiv.refl _).sumCongr a) ((Equiv.refl _).prodCongr b)
      (by rintro (_|i); exact rfl; exact ha i) ?_ ?_ ?_
    · rintro (_|i) p
      · rfl
      · exact hb i p.2
    · rintro (_|i)
      · rfl
      · exact hs i
    · exact fun p ↦ congrArg (g (v.signal p.1)) (hf p.2)
  | drop d d' s s' f =>
    dsimp
    rw [← assoc]
    exact fst (v.ctx.prod d) d' (Sum.elim v.start s) s'
      (fun p ↦ g (v.signal p.1) (f p.2))

def prod : Deck F A → Deck F B → Deck F (A × B) :=
  Quot.lift₂ (merge Prod.mk) (merge_congr _)
    (fun _ _ _ h ↦ (merge_swap ..).trans
      ((merge_congr _ _ _ _ h).trans (merge_swap ..).symm))

end Deck

abbrev Ctx.nil (F : Flow) : F.Ctx := Ctx.ofFamily (fun i : Empty ↦ nomatch i)

namespace Deck

def point (a : A) : Deck F A := mk (.nil F) 0 (fun _ ↦ a)

variable (c c' : F.Ctx) (s : c.I → ℝ) (s' : c'.I → ℝ)
variable (x : Deck F A) (y : Deck F B) (z : Deck F C)

theorem mk_const (a : A) : mk c s (fun _ ↦ a) = point a :=
  (fst c (.nil F) s 0 (fun _ ↦ a)).symm.trans (snd c (.nil F) s 0 (fun _ ↦ a))

theorem push_mk (f : c.Ω → A) (g : A → B) :
    (mk c s f).push g = mk c s (g ∘ f) := rfl

theorem retime_mk (f : c.Ω → A) (h) :
    (mk c s f).retime h = mk c (h ∘ s) f := rfl

theorem prod_mk (f : c.Ω → A) (g : c'.Ω → B) :
    (mk c s f).prod (mk c' s' g) =
      mk (c.prod c') (Sum.elim s s') (fun p ↦ (f p.1, g p.2)) := rfl

@[simp] theorem push_point (a : A) (g : A → B) :
    (point a : Deck F A).push g = point (g a) := rfl

@[simp] theorem push_id : x.push id = x := by induction x using induction; rfl
@[simp] theorem push_const (b : B) : x.push (fun _ ↦ b) = point b := by
  induction x using induction; exact mk_const ..

@[simp] theorem push_push (f : A → B) (g : B → C) :
    (x.push f).push g = x.push (g ∘ f) := by induction x using induction; rfl

@[simp] theorem prod_push (f : A → C) (g : B → D) :
    (x.push f).prod (y.push g) = (x.prod y).push (Prod.map f g) := by
  induction x using induction; induction y using induction; rfl

@[simp] theorem point_prod (a : A) :
    (point a).prod y = y.push (fun b ↦ (a, b)) := by
  induction y using induction with
  | mk d s f => exact snd (.nil F) d 0 s (fun p ↦ (a, f p))

@[simp] theorem prod_point (b : B) :
    x.prod (point b) = x.push (fun a ↦ (a, b)) := by
  induction x using induction with
  | mk d s f => exact fst d (.nil F) s 0 (fun p ↦ (f p, b))

@[simp] theorem push_fst : (x.prod y).push Prod.fst = x := by
  induction x using induction; induction y using induction
  exact fst ..

@[simp] theorem push_snd : (x.prod y).push Prod.snd = y := by
  induction x using induction; induction y using induction
  exact snd ..

theorem prod_comm : x.prod y = (y.prod x).push Prod.swap := by
  induction x using induction; induction y using induction
  rw [prod_mk, swap]
  rfl

theorem prod_assoc : (x.prod y).prod z =
    (x.prod (y.prod z)).push (fun p ↦ ((p.1, p.2.1), p.2.2)) := by
  induction x using induction; induction y using induction; induction z using induction
  rw [prod_mk, prod_mk, prod_mk, prod_mk, push_mk, ← assoc]

  rfl

@[simp] theorem retime_point (a : A) (h) :
    (point a : Deck F A).retime h = point a :=
  mk_const _ _ _

@[simp] theorem retime_id : x.retime id = x := by induction x using induction; rfl

@[simp] theorem retime_retime (g h) :
    (x.retime g).retime h = x.retime (h ∘ g) := by induction x using induction; rfl

@[simp] theorem retime_push (f : A → B) (h) :
    (x.push f).retime h = (x.retime h).push f := by induction x using induction; rfl

@[simp] theorem retime_prod (h) :
    (x.prod y).retime h = (x.retime h).prod (y.retime h) := by
  induction x using induction; induction y using induction
  rw [prod_mk, retime_mk, retime_mk, retime_mk, prod_mk]
  congr 1
  funext i; cases i <;> rfl

/-! Support -/

def support (x : Deck F A) : Set A :=
  Quot.lift (fun v ↦ Set.range v.signal) (by
    intro v w e
    cases e with
    | reindex a b ha hb hs hf =>
      dsimp
      rw [funext hf]
      exact b.surjective.range_comp _
    | drop d d' s s' f =>
      exact Prod.fst_surjective.range_comp f) x

@[simp] theorem support_mk (f : c.Ω → A) :
    (mk c s f).support = Set.range f := rfl

theorem support_finite : x.support.Finite := by
  induction x using induction
  exact Set.finite_range _

theorem support_nonempty : x.support.Nonempty := by
  induction x using induction
  exact Set.range_nonempty _

@[simp] theorem support_point (a : A) :
    (point a : Deck F A).support = {a} :=
  by rw [point, support_mk, Set.range_const]

@[simp] theorem support_push (f : A → B) :
    (x.push f).support = f '' x.support := by
  induction x using induction; simp [push_mk, Set.range_comp]

@[simp] theorem support_prod :
    (x.prod y).support = x.support ×ˢ y.support := by
  induction x using induction; induction y using induction
  rw [prod_mk, support_mk, support_mk, support_mk]
  ext ⟨a, b⟩
  exact ⟨by rintro ⟨⟨i, j⟩, h⟩; exact ⟨⟨i, congrArg Prod.fst h⟩, ⟨j, congrArg Prod.snd h⟩⟩,
    by rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩; exact ⟨(i, j), rfl⟩⟩

@[simp] theorem support_retime (h) : (x.retime h).support = x.support := by
  induction x using induction; rfl

theorem push_congr {f g : A → B} (h : x.support.EqOn f g) :
    x.push f = x.push g := by
  induction x using induction
  rw [push_mk, push_mk]
  exact congrArg _ (funext (fun i ↦ h (Set.mem_range_self i)))

/-! The convolution monoid -/

variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

instance : Zero (Deck F A) := ⟨point 0⟩
instance : Add (Deck F A) := ⟨fun x y ↦ (x.prod y).push (fun p ↦ p.1 + p.2)⟩

theorem zero_def : (0 : Deck F A) = point 0 := rfl
theorem add_def (x y : Deck F A) :
    x + y = (x.prod y).push (fun p ↦ p.1 + p.2) := rfl

theorem add_mk (f : c.Ω → A) (g : c'.Ω → A) :
    mk c s f + mk c' s' g =
    mk (c.prod c') (Sum.elim s s') (fun p ↦ f p.1 + g p.2) := rfl

instance : AddCommMonoid (Deck F A) where
  zero_add x := by
    rw [zero_def, add_def, point_prod, push_push]
    simp only [Function.comp_def, zero_add]
    exact x.push_id
  add_zero x := by
    rw [zero_def, add_def, prod_point, push_push]
    simp only [Function.comp_def, add_zero]
    exact x.push_id
  add_comm x y := by
    rw [add_def, add_def, x.prod_comm y, push_push]
    exact push_congr _ (fun _ _ ↦ add_comm ..)
  add_assoc x y z := by
    induction x using induction; induction y using induction; induction z using induction
    rw [add_mk, add_mk, add_mk, add_mk, ← assoc]
    simp only [add_assoc]
  nsmul := nsmulRec

def map (x : Deck F A) (f : A →+ B) : Deck F B := x.push f

@[simp] theorem map_point (a : A) (f : A →+ B) :
    (point a : Deck F A).map f = point (f a) := rfl

theorem map_mk (f : c.Ω → A) (g : A →+ B) :
    (mk c s f).map g = mk c s (g ∘ f) := rfl

@[simp] theorem map_id : x.map (.id A) = x := x.push_id
@[simp] theorem map_bot : x.map (0 : A →+ B) = 0 := x.push_const 0

@[simp] theorem map_map (f : A →+ B) (g : B →+ C) :
    (x.map f).map g = x.map (g.comp f) := x.push_push f g

@[simp] theorem zero_map (f : A →+ B) : (0 : Deck F A).map f = 0 := by
  rw [zero_def, zero_def, map_point, map_zero]

@[simp] theorem add_map (x y : Deck F A) (f : A →+ B) :
    (x + y).map f = x.map f + y.map f := by
  unfold map
  rw [add_def, add_def, prod_push, push_push, push_push]
  exact push_congr _ (fun _ _ ↦ map_add ..)

def mapHom (F : Flow) (f : A →+ B) : Deck F A →+ Deck F B where
  toFun x := x.map f
  map_zero' := zero_map f
  map_add' x y := add_map x y f

@[simp] theorem nsmul_map (n : ℕ) (f : A →+ B) :
    (n • x).map f = n • x.map f :=
  map_nsmul (mapHom F f) n x

variable {ι : Type*}

@[simp] theorem sum_map (s : Finset ι) (x : ι → Deck F A) (f : A →+ B) :
    (∑ i ∈ s, x i).map f = ∑ i ∈ s, (x i).map f :=
  map_sum (mapHom F f) x s

theorem map_congr {f g : A →+ B} (h : x.support.EqOn f g) :
    x.map f = x.map g := x.push_congr h

@[simp] theorem map_fst : (x.prod y).map (.fst ..) = x := x.push_fst y
@[simp] theorem map_snd : (x.prod y).map (.snd ..) = y := x.push_snd y

@[simp] theorem map_prodMap [AddCommGroup D] (f : A →+ C) (g : B →+ D) :
    (x.prod y).map (f.prodMap g) = (x.map f).prod (y.map g) :=
  (x.prod_push y f g).symm

theorem prod_eq : x.prod y = x.map (.inl ..) + y.map (.inr ..) := by
  rw [add_def, ← map_prodMap, map, push_push]
  nth_rw 1 [← (x.prod y).push_id]
  apply push_congr
  intro p _
  simp

@[simp] theorem zero_prod : (0 : Deck F A).prod y = y.map (.inr ..) := by
  rw [prod_eq, zero_map, zero_add]

@[simp] theorem prod_zero : x.prod (0 : Deck F B) = x.map (.inl ..) := by
  rw [prod_eq, zero_map, add_zero]

theorem add_prod (x' : Deck F A) (y' : Deck F B) :
    (x + x').prod (y + y') = x.prod y + x'.prod y' := by
  simp only [prod_eq, add_map]
  rw [add_add_add_comm]

theorem nsmul_prod (n : ℕ) :
    n • (x.prod y) = (n • x).prod (n • y) := by
  rw [prod_eq, prod_eq, nsmul_map, nsmul_map, smul_add]

theorem sum_prod (s : Finset ι) (x : ι → Deck F A) (y : ι → Deck F B) :
    (∑ i ∈ s, x i).prod (∑ i ∈ s, y i) = ∑ i ∈ s, (x i).prod (y i) := by
  simp only [prod_eq, sum_map, Finset.sum_add_distrib]

@[simp] theorem retime_zero (h) : (0 : Deck F A).retime h = 0 := retime_point ..

@[simp] theorem retime_add (x y : Deck F A) (h) :
    (x + y).retime h = x.retime h + y.retime h := by simp [add_def]

@[simp] theorem retime_map (f : A →+ B) (h) :
    (x.map f).retime h = (x.retime h).map f := x.retime_push f h

@[simp] theorem retime_sum (s : Finset ι) (x : ι → Deck F A) (h) :
    (∑ i ∈ s, x i).retime h = ∑ i ∈ s, (x i).retime h :=
  map_sum (show Deck F A →+ Deck F A from
    ⟨⟨(·.retime h), retime_zero h⟩, fun _ _ ↦ retime_add ..⟩) x s

def flip : Deck F A := x.map (-AddMonoidHom.id _)

@[simp] theorem flip_flip : x.flip.flip = x := by
  rw [flip, flip, map_map]
  exact (x.map_congr (g := .id A) (fun a _ ↦ neg_neg a)).trans x.map_id

@[simp] theorem flip_zero : (0 : Deck F A).flip = 0 := zero_map _
@[simp] theorem flip_add (x y : Deck F A) : (x + y).flip = x.flip + y.flip :=
  add_map ..

theorem map_opposite (f : A →+ B) : x.map (-f) = (x.map f).flip := by
  rw [flip, map_map]
  rfl

@[simp] theorem map_flip (f : A →+ B) : x.flip.map f = (x.map f).flip := by
  rw [← map_opposite, flip, map_map]
  exact x.map_congr (fun a _ ↦ map_neg f a)

@[simp] theorem flip_prod : (x.prod y).flip = x.flip.prod y.flip :=
  x.map_prodMap y (-AddMonoidHom.id A) (-AddMonoidHom.id B)

@[simp] theorem support_zero : (0 : Deck F A).support = {0} := support_point _

@[simp] theorem support_map (f : A →+ B) : (x.map f).support = f '' x.support :=
  x.support_push f

open scoped Pointwise in
@[simp] theorem support_add (x y : Deck F A) :
    (x + y).support = x.support + y.support := by
  rw [add_def, support_push, support_prod, Set.image_prod]
  rfl

end Deck
end OAI.NumberTheory.RankCircuits.Flow
