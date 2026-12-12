module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Narrow
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Chart

/-!
# Label-side interface for wire equations

The calculus on **one interval**, for groups of finite normalized logarithmic order.
The size convention already takes the interval as unit.

Direction reminder: an identity arrow on labels goes from larger to smaller.
The quotient of *labels* corresponds to taking a subgroup on the wire side.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open LimitStates Filter

variable {ι : Type} [Digit]

structure LabelOperators (S : Scale ι) where
  Obj (X : ι → Type) [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X] : Type 1
  [order : ∀ {X : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X], PartialOrder (Obj X)]
  [bounds : ∀ {X : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X], BoundedOrder (Obj X)]

  Map {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (f : ∀ i, X i →+ Y i) (a : Obj X) (b : Obj Y) : Prop

  arrow_id_iff {X : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    {a b : Obj X} : Map (fun _ => .id _) a b ↔ b ≤ a
  arrow_comp {X Y Z : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    [∀ i, Alphabet (Z i)] [∀ i, AddCommGroup (Z i)] [S.Narrow Z]
    {a : Obj X} {b : Obj Y} {c : Obj Z} {g : ∀ i, Y i →+ Z i}
    {f : ∀ i, X i →+ Y i} : Map g b c → Map f a b → Map (fun i => (g i).comp (f i)) a c
  arrow_congr {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    {a : Obj X} {b : Obj Y} {f g : ∀ i, X i →+ Y i} :
    Map f a b → (∀ᶠ i in S.U, f i = g i) → Map g a b

  arrow_add {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    {a : Obj X} {b : Obj Y} {f g : ∀ i, X i →+ Y i} :
    Map f a b → Map g a b → Map (f + g) a b
  arrow_neg {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    {a : Obj X} {b : Obj Y} {f : ∀ i, X i →+ Y i} : Map f a b → Map (-f) a b
  arrow_zero {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (a : Obj X) (b : Obj Y) : Map 0 a b
  arrow_top {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (f : ∀ i, X i →+ Y i) (b : Obj Y) : Map f ⊤ b
  arrow_bot {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (f : ∀ i, X i →+ Y i) (a : Obj X) : Map f a ⊥

  pack {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (a : Obj X) (b : Obj Y) : Obj (fun i => X i × Y i)
  arrow_fst {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (a : Obj X) (b : Obj Y) : Map (fun _ => .fst _ _) (pack a b) a
  arrow_snd {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (a : Obj X) (b : Obj Y) : Map (fun _ => .snd _ _) (pack a b) b
  arrow_inl {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (a : Obj X) (b : Obj Y) : Map (fun _ => .inl _ _) a (pack a b)
  arrow_inr {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (a : Obj X) (b : Obj Y) : Map (fun _ => .inr _ _) b (pack a b)

  packPi {J : Type} [Finite J] {X : J → ι → Type}
    [∀ j i, Alphabet (X j i)] [∀ j i, AddCommGroup (X j i)] [∀ j, S.Narrow (X j)]
    (a : ∀ j, Obj (X j)) : Obj (fun i => ∀ j, X j i)
  arrow_eval {J : Type} [Finite J] {X : J → ι → Type}
    [∀ j i, Alphabet (X j i)] [∀ j i, AddCommGroup (X j i)] [∀ j, S.Narrow (X j)]
    (a : ∀ j, Obj (X j)) (j : J) :
    Map (fun i => Pi.evalAddMonoidHom (fun j => X j i) j) (packPi a) (a j)

  arrow_single {J : Type} [Finite J] {X : J → ι → Type}
    [∀ j i, Alphabet (X j i)] [∀ j i, AddCommGroup (X j i)] [∀ j, S.Narrow (X j)]
    [DecidableEq J] (a : ∀ j, Obj (X j)) (j : J) :
    Map (fun i => AddMonoidHom.single (fun j => X j i) j) (a j) (packPi a)

  run {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (e : ∀ i, X i ≃+ Y i) (a : Obj X) : Obj Y
  arrow_run {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (e : ∀ i, X i ≃+ Y i) (a : Obj X) :
    Map (fun i => (e i).toAddMonoidHom) a (run e a)
  arrow_run_symm {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (e : ∀ i, X i ≃+ Y i) (a : Obj X) :
    Map (fun i => (e i).symm.toAddMonoidHom) (run e a) a

  gradeQ {X Q K : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Q i)] [∀ i, AddCommGroup (Q i)] [S.Narrow Q]
    [∀ i, Alphabet (K i)] [∀ i, AddCommGroup (K i)] [S.Narrow K]
    (e : ∀ i, X i ≃ Q i × K i) (he : ∀ i, GoodChart (e i)) (a : Obj X) : Obj Q
  gradeK {X Q K : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Q i)] [∀ i, AddCommGroup (Q i)] [S.Narrow Q]
    [∀ i, Alphabet (K i)] [∀ i, AddCommGroup (K i)] [S.Narrow K]
    (e : ∀ i, X i ≃ Q i × K i) (he : ∀ i, GoodChart (e i)) (a : Obj X) : Obj K
  arrow_gradeQ_iff {X Q K Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Q i)] [∀ i, AddCommGroup (Q i)] [S.Narrow Q]
    [∀ i, Alphabet (K i)] [∀ i, AddCommGroup (K i)] [S.Narrow K]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (e : ∀ i, X i ≃ Q i × K i) (he : ∀ i, GoodChart (e i))
    (f : ∀ i, Q i →+ Y i) (a : Obj X) (b : Obj Y) :
    Map f (gradeQ e he a) b ↔ Map (fun i => (f i).comp (he i).proj) a b
  arrow_gradeK_iff {X Q K Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Q i)] [∀ i, AddCommGroup (Q i)] [S.Narrow Q]
    [∀ i, Alphabet (K i)] [∀ i, AddCommGroup (K i)] [S.Narrow K]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (e : ∀ i, X i ≃ Q i × K i) (he : ∀ i, GoodChart (e i))
    (f : ∀ i, Y i →+ K i) (a : Obj X) (b : Obj Y) :
    Map f b (gradeK e he a) ↔ Map (fun i => (he i).incl.comp (f i)) b a

  size {X : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    (a : Obj X) : ℝ
  size_bot {X : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    : size (⊥ : Obj X) = 0
  size_top {X : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    : size (⊤ : Obj X) = S.span X
  size_strictMono {X : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    : StrictMono (size (X := X))
  size_pack {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (a : Obj X) (b : Obj Y) : size (pack a b) = size a + size b
  size_packPi {J : Type} [Fintype J] {X : J → ι → Type}
    [∀ j i, Alphabet (X j i)] [∀ j i, AddCommGroup (X j i)] [∀ j, S.Narrow (X j)]
    (a : ∀ j, Obj (X j)) : size (packPi a) = ∑ j, size (a j)
  size_run {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (e : ∀ i, X i ≃+ Y i) (a : Obj X) : size (run e a) = size a
  size_grade {X Q K : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    [∀ i, Alphabet (Q i)] [∀ i, AddCommGroup (Q i)] [S.Narrow Q]
    [∀ i, Alphabet (K i)] [∀ i, AddCommGroup (K i)] [S.Narrow K]
    (e : ∀ i, X i ≃ Q i × K i) (he : ∀ i, GoodChart (e i)) (a : Obj X) :
    size (gradeQ e he a) + size (gradeK e he a) = size a

attribute [instance] LabelOperators.order LabelOperators.bounds

end OAI.NumberTheory.Transcendence.PeriodBounds
