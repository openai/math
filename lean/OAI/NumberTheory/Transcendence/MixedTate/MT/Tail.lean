module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Formal stability

Model the formal inversion of an endofunctor F (in the application:
Tate twist) by *tails*: sequences eventually coherent for F and germs
of coherent maps. This amounts to the usual colimit definition:
objects represented by stage n data, morphisms represented after
passing to a sufficiently late stage; see `Rep`. Useful because most
categorical laws can be verified pointwise after passing to the tail.
Here we develop it for preadditive categories; in a sequel we give
it the triangulated structure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open CategoryTheory Category Limits Preadditive Filter

/-- A formal stable object for F. -/
structure Tail {C : Type*} [Category* C] (F : C ⥤ C) where
  val : ℕ → C
  go (n : ℕ) : F.obj (val n) ⟶ val (n+1)
  coherent : ∀ᶠ n in atTop, IsIso (go n)

namespace Tail

variable {C : Type*} [Category* C] {F : C ⥤ C} {X Y Z : Tail F}

abbrev Family (X Y : Tail F) := ∀ n, X.val n ⟶ Y.val n

def Along (a : Family X Y) (n : ℕ) : Prop :=
  F.map (a n) ≫ Y.go n = X.go n ≫ a (n+1)

def Coherent (a : Family X Y) : Prop := ∀ᶠ n in atTop, Along a n

abbrev Arrow (X Y : Tail F) := {a : Family X Y // Coherent a}

def relation (X Y : Tail F) : Setoid (Arrow X Y) :=
  ⟨fun a b => ∀ᶠ n in atTop, a.1 n = b.1 n,
   fun _ => .of_forall fun _ => rfl, fun e => e.mono fun _ => Eq.symm,
   fun d e => d.mp (e.mono fun _ b a => a.trans b)⟩

def Hom (X Y : Tail F) := Quotient (relation X Y)

def pack (a : Family X Y) (h : Coherent a) : Hom X Y :=
  Quotient.mk _ ⟨a, h⟩

def atN (f : Hom X Y) : Family X Y := (Quotient.out f).1

theorem coherent_at (f : Hom X Y) : Coherent (atN f) := (Quotient.out f).2

theorem pack_val (f : Hom X Y) : pack (atN f) (coherent_at f) = f := Quotient.out_eq _

theorem at_pack (a : Family X Y) (h : Coherent a) :
    ∀ᶠ n in atTop, atN (pack a h) n = a n :=
  Quotient.exact (pack_val _)

theorem ext_at {f g : Hom X Y} (e : ∀ᶠ n in atTop, atN f n = atN g n) : f = g :=
  (pack_val f).symm.trans ((Quotient.sound e).trans (pack_val g))

attribute [irreducible] Hom pack atN

theorem along_id (X : Tail F) (n : ℕ) : Along (fun t => 𝟙 (X.val t)) n := by
  simp [Along]

theorem Along.comp {n : ℕ} {a : Family X Y} {b : Family Y Z}
    (ha : Along a n) (hb : Along b n) : Along (fun t => a t ≫ b t) n := by
  rw [Along, F.map_comp, assoc, hb, ← assoc, ha, assoc]

instance hasCategoryStruct : CategoryStruct (Tail F) where
  Hom := Hom
  id X := pack _ (Eventually.of_forall (along_id X))
  comp f g := pack (fun n => atN f n ≫ atN g n)
    (((coherent_at f).and (coherent_at g)).mono (fun _ h => h.1.comp h.2))

theorem at_id (X : Tail F) : ∀ᶠ n in atTop, atN (𝟙 X) n = 𝟙 (X.val n) := at_pack ..

theorem at_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ᶠ n in atTop, atN (f ≫ g) n = atN f n ≫ atN g n := at_pack ..

instance : Category (Tail F) where
  id_comp {X _} f := ext_at (by
    filter_upwards [at_comp (𝟙 _) f, at_id X] with n h g
    rw [h, g, id_comp])
  comp_id {_ Y} f := ext_at (by
    filter_upwards [at_comp f (𝟙 _), at_id Y] with n h g
    rw [h, g, Category.comp_id])
  assoc f g h := ext_at (by
    filter_upwards [at_comp (f ≫ g) h, at_comp f g, at_comp f (g ≫ h), at_comp g h]
      with n a b c d
    rw [a, b, c, d, assoc])

section
variable [Preadditive C]

theorem along_zero (X Y : Tail F) [F.Additive] (n : ℕ) : Along (0 : Family X Y) n := by
  simp [Along]

theorem Along.add [F.Additive] {n} {a b : Family X Y} (u : Along a n) (v : Along b n) :
    Along (a+b) n := by
  unfold Along at u v
  simp only [Along, Pi.add_apply, F.map_add, add_comp, u, v, comp_add]

theorem Along.neg [F.Additive] {n} {a : Family X Y} (u : Along a n) : Along (-a) n := by
  unfold Along at u
  simp only [Along, Pi.neg_apply, F.map_neg, neg_comp, u, comp_neg]

instance [F.Additive] : Zero (X ⟶ Y) := ⟨pack _ (Eventually.of_forall (along_zero X Y))⟩

instance [F.Additive] : Add (X ⟶ Y) :=
  ⟨fun f g => pack _ (((coherent_at f).and (coherent_at g)).mono fun _ h => h.1.add h.2)⟩

instance [F.Additive] : Neg (X ⟶ Y) :=
  ⟨fun f => pack _ ((coherent_at f).mono fun _ h => h.neg)⟩

variable [F.Additive]

theorem at_zero (X Y : Tail F) : ∀ᶠ n in atTop, atN (0 : X ⟶ Y) n = 0 := at_pack ..

theorem at_add (f g : X ⟶ Y) :
    ∀ᶠ n in atTop, atN (f + g) n = atN f n + atN g n := at_pack ..

theorem at_neg (f : X ⟶ Y) : ∀ᶠ n in atTop, atN (-f) n = -atN f n := at_pack ..

end

/-- Eventual representative. -/
def Trace (f : X ⟶ Y) (a : Family X Y) : Prop := ∀ᶠ n in atTop, atN f n = a n

theorem tr (f : X ⟶ Y) : Trace f (atN f) := Eventually.of_forall fun _ => rfl

variable {f f' : X ⟶ Y} {g : Y ⟶ Z} {a a' : Family X Y} {b : Family Y Z}

namespace Trace

theorem eq_iff (h : Trace f a) (k : Trace f' a') :
    f = f' ↔ ∀ᶠ n in atTop, a n = a' n :=
  ⟨by rintro rfl; exact (h.and k).mono fun _ w => w.1.symm.trans w.2,
   fun t => ext_at (((h.and k).and t).mono fun _ w => w.1.1.trans (w.2.trans w.1.2.symm))⟩

theorem eq (h : Trace f a) (k : Trace f' a') (e : ∀ n, a n = a' n) : f = f' :=
  (eq_iff h k).mpr (Eventually.of_forall e)

theorem id (X : Tail F) : Trace (𝟙 X) (fun _ => 𝟙 _) := at_id X

theorem comp (h : Trace f a) (k : Trace g b) :
    Trace (f ≫ g) (fun n => a n ≫ b n) := by
  filter_upwards [at_comp f g, h, k] with n c u v using c.trans (by rw [u, v])

variable [Preadditive C] [F.Additive]

theorem add (h : Trace f a) (k : Trace f' a') :
    Trace (f+f') (fun n => a n + a' n) := by
  filter_upwards [at_add f f', h, k] with n c u v using c.trans (by rw [u, v])

theorem zero : Trace (0 : X ⟶ Y) (fun _ => 0) := at_zero X Y

theorem neg (h : Trace f a) : Trace (-f) (fun n => -a n) := by
  filter_upwards [at_neg f, h] with n c u using c.trans (by rw [u])

end Trace

section

variable [Preadditive C] [F.Additive]

instance : AddCommGroup (X ⟶ Y) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add f := (Trace.zero.add (tr f)).eq (tr f) (fun _ => zero_add _)
  add_zero f := ((tr f).add .zero).eq (tr f) (fun _ => add_zero _)
  add_comm f g := ((tr f).add (tr g)).eq ((tr g).add (tr f)) (fun _ => add_comm ..)
  add_assoc f g h := (((tr f).add (tr g)).add (tr h)).eq
    ((tr f).add ((tr g).add (tr h))) (fun _ => add_assoc ..)
  neg_add_cancel f := ((tr f).neg.add (tr f)).eq .zero (fun _ => neg_add_cancel _)

instance : Preadditive (Tail F) where
  add_comp _ _ _ f g h := by
    have := (((tr f).add (tr g)).comp (tr h)).eq
      (((tr f).comp (tr h)).add ((tr g).comp (tr h))) (fun _ => add_comp ..)
    exact this
  comp_add _ _ _ f g h := by
    have := ((tr f).comp ((tr g).add (tr h))).eq
      (((tr f).comp (tr g)).add ((tr f).comp (tr h))) (fun _ => comp_add ..)
    exact this

end

/-! ## Colimit description -/

variable {n : ℕ}

def Live (X : Tail F) (n : ℕ) := ∀ m, n ≤ m → IsIso (X.go m)

theorem Live.inc (x : Live X n) {m} (e : n ≤ m) : Live X m :=
  fun _ t => x _ (e.trans t)

theorem live (X : Tail F) : ∀ᶠ n in atTop, Live X n := by
  obtain ⟨n, x⟩ := eventually_atTop.1 X.coherent
  exact eventually_atTop.2 ⟨n, fun _ e => Live.inc x e⟩

def Runs (n : ℕ) (a : Family X Y) := ∀ m, n ≤ m → Along a m

theorem Runs.coherent (h : Runs n a) : Coherent a := eventually_atTop.2 ⟨n, h⟩

theorem Runs.eq (ra : Runs n a) (rb : Runs n a') (x : Live X n)
    (e : a n = a' n) (m) (le : n ≤ m) : a m = a' m := by
  induction m, le using Nat.le_induction with
  | base => exact e
  | succ m l ih =>
    have := x m l
    rw [← cancel_epi (X.go m), ← ra m l, ← rb m l, ih]

/-- A germ is represented at stage n by u: on stages ≥ n the objects
are coherent and the germ is represented by the coherent extension of u. -/
structure Rep (f : X ⟶ Y) (u : X.val n ⟶ Y.val n) : Prop where
  src : Live X n
  tgt : Live Y n
  extend : ∃ a, Runs n a ∧ Trace f a ∧ a n = u

theorem rep (f : X ⟶ Y) : ∀ᶠ n in atTop, Rep f (atN f n) := by
  obtain ⟨m, r⟩ := eventually_atTop.1 (coherent_at f)
  filter_upwards [live X, live Y, eventually_ge_atTop m] with n x y l
  exact ⟨x, y, _, fun _ t => r _ (l.trans t), tr f, rfl⟩

namespace Rep

variable {u u' : X.val n ⟶ Y.val n} {v : Y.val n ⟶ Z.val n}

theorem id (x : Live X n) : Rep (𝟙 X) (𝟙 (X.val n)) :=
  ⟨x, x, _, fun _ _ => along_id .., Trace.id X, rfl⟩

theorem comp (r : Rep f u) (s : Rep g v) : Rep (f ≫ g) (u ≫ v) := by
  obtain ⟨a, ra, ta, rfl⟩ := r.extend
  obtain ⟨b, rb, tb, rfl⟩ := s.extend
  exact ⟨r.src, s.tgt, _, fun _ l => (ra _ l).comp (rb _ l), ta.comp tb, rfl⟩

theorem eq (r : Rep f u) (s : Rep f' u') (h : u = u') : f = f' := by
  obtain ⟨a, ra, ta, rfl⟩ := r.extend
  obtain ⟨b, rb, tb, rfl⟩ := s.extend
  exact (ta.eq_iff tb).mpr (eventually_atTop.2 ⟨n, ra.eq rb r.src h⟩)

theorem next (r : Rep f u) {w : X.val (n+1) ⟶ Y.val (n+1)}
    (c : F.map u ≫ Y.go n = X.go n ≫ w) : Rep f w := by
  obtain ⟨a, ra, t, rfl⟩ := r.extend
  have := r.src _ le_rfl
  refine ⟨r.src.inc (Nat.le_succ _), r.tgt.inc (Nat.le_succ _), a,
    fun _ l => ra _ ((Nat.le_succ n).trans l), t, ?_⟩
  rw [← cancel_epi (X.go n), ← ra _ le_rfl, c]

variable [Preadditive C] [F.Additive]

theorem zero (x : Live X n) (y : Live Y n) : Rep (0 : X ⟶ Y) (0 : X.val n ⟶ Y.val n) :=
  ⟨x, y, _, fun _ _ => along_zero .., Trace.zero, rfl⟩

theorem add (r : Rep f u) (s : Rep f' u') : Rep (f+f') (u+u') := by
  obtain ⟨a, ra, ta, rfl⟩ := r.extend
  obtain ⟨b, rb, tb, rfl⟩ := s.extend
  exact ⟨r.src, s.tgt, a+b, fun _ l => (ra _ l).add (rb _ l), ta.add tb, rfl⟩

end Rep

private theorem extend_series {D : ℕ → Type*} (base : ∀ k, D k) (u : D n)
    (s : ∀ k, n ≤ k → D k → D (k+1)) :
    ∃ seq : ∀ k, D k, seq n = u ∧ ∀ k (l : n ≤ k), seq (k+1) = s k l (seq k) := by
  let d {k} (l : n ≤ k) := Nat.leRec (motive := fun k _ => D k) u (fun {k} => s k) l
  refine ⟨fun k => if l : n ≤ k then d l else base k, ?_, fun k l => ?_⟩
  · beta_reduce; rw [dite_eq_left le_rfl]; exact Nat.leRec_self ..
  · beta_reduce; rw [dite_eq_left l, dite_eq_left (l.trans (Nat.le_succ _))]
    exact Nat.leRec_succ _ _ l

variable [Preadditive C]

theorem lift (x : Live X n) (y : Live Y n) (u : X.val n ⟶ Y.val n) : ∃ f, Rep f u := by
  obtain ⟨a, e, step⟩ := extend_series (D := fun k => X.val k ⟶ Y.val k) (fun _ => 0) u
    (fun k l z => have := x k l; inv (X.go k) ≫ F.map z ≫ Y.go k)
  have ra : Runs n a := by
    intro k l
    have := x k l
    rw [Along, step k l]
    exact (IsIso.hom_inv_id_assoc ..).symm
  exact ⟨pack _ ra.coherent, x, y, a, ra, at_pack .., e⟩

theorem iso (x : Live X n) (y : Live Y n) (e : X.val n ≅ Y.val n) :
    ∃ g : X ≅ Y, Rep g.hom e.hom ∧ Rep g.inv e.inv := by
  obtain ⟨a, r⟩ := lift x y e.hom
  obtain ⟨b, s⟩ := lift y x e.inv
  exact ⟨⟨a, b, (r.comp s).eq (.id x) e.hom_inv_id, (s.comp r).eq (.id y) e.inv_hom_id⟩, r, s⟩

variable (F)

theorem symbol (n : ℕ) (x : C) : ∃ X : Tail F, Live X n ∧ X.val n = x := by
  obtain ⟨s, e, step⟩ := extend_series (D := fun _ => C) (fun _ => x) x
    (n := n) (fun _ _ => F.obj)
  let g (k) : F.obj (s k) ⟶ s (k+1) := if l : n ≤ k then eqToHom (step k l).symm else 0
  have v (k) (l : n ≤ k) : IsIso (g k) := by unfold g; rw [dite_eq_left l]; infer_instance
  exact ⟨⟨s, g, eventually_atTop.2 ⟨n, v⟩⟩, v, e⟩

/-- Chosen symbol for every object, assembled into a functor. -/
def token (n : ℕ) (x : C) : Tail F := (symbol F n x).choose
theorem token_live (n : ℕ) (x : C) : Live (token F n x) n :=
  (symbol F n x).choose_spec.1

def tokenIso (n : ℕ) (x : C) : (token F n x).val n ≅ x :=
  eqToIso (symbol F n x).choose_spec.2

theorem token_lift (n : ℕ) {x y : C} (u : x ⟶ y) :
    ∃ f, Rep f ((tokenIso F n x).hom ≫ u ≫ (tokenIso F n y).inv) :=
  lift (token_live F n _) (token_live F n _) _

def inc (n : ℕ) : C ⥤ Tail F where
  obj := token F n
  map u := (token_lift F n u).choose
  map_id x := (token_lift F n _).choose_spec.eq (.id (token_live F n x)) (by simp)
  map_comp u v := (token_lift F n _).choose_spec.eq
    ((token_lift F n u).choose_spec.comp (token_lift F n v).choose_spec) (by simp)

theorem live_inc (n : ℕ) (x : C) : Live ((inc F n).obj x) n := token_live F n _

def atInc (n : ℕ) (x : C) : ((inc F n).obj x).val n ≅ x := tokenIso ..

theorem rep_inc (n : ℕ) {x y : C} (u : x ⟶ y) :
    Rep ((inc F n).map u) ((atInc F n x).hom ≫ u ≫ (atInc F n y).inv) :=
  (token_lift ..).choose_spec

def after (n : ℕ) (x : C) : ((inc F n).obj x).val (n+1) ≅ F.obj x :=
  have := live_inc F n x n le_rfl
  (asIso (((inc F n).obj x).go n)).symm ≪≫ F.mapIso (atInc F n x)

theorem rep_after (n : ℕ) {x y : C} (u : x ⟶ y) :
    Rep ((inc F n).map u) ((after F n x).hom ≫ F.map u ≫ (after F n y).inv) := by
  apply (rep_inc F n u).next
  simp [after]

theorem after_iso (n : ℕ) (x : C) :
    ∃ e : (inc F n).obj x ≅ (inc F (n+1)).obj (F.obj x),
      Rep e.hom ((after F n x).hom ≫ (atInc F (n+1) (F.obj x)).inv) := by
  obtain ⟨e, h, _⟩ := iso ((live_inc F n _).inc (Nat.le_succ _)) (live_inc F _ _)
    (after F n x ≪≫ (atInc F (n+1) (F.obj x)).symm)
  exact ⟨e, h⟩

def transition (n : ℕ) : inc F n ≅ F ⋙ inc F (n+1) :=
  NatIso.ofComponents (fun x => (after_iso F n x).choose) (fun {x y} u =>
    ((rep_after F n u).comp (after_iso F n y).choose_spec).eq
      ((after_iso F n x).choose_spec.comp (rep_inc F (n+1) (F.map u))) (by simp))

variable {F}

/-- Every stable object comes from every stage it's live at. -/
theorem live_iso (x : Live X n) : Nonempty ((inc F n).obj (X.val n) ≅ X) :=
  ⟨(iso (live_inc F n _) x (atInc ..)).choose⟩

instance [F.Additive] : (inc F n).Additive where
  map_add {x y} u v := (rep_inc F n (u+v)).eq ((rep_inc F n u).add (rep_inc F n v))
    (by rw [add_comp, comp_add])

instance [F.Additive] [HasZeroObject C] : HasZeroObject (Tail F) where
  zero := ⟨_, (inc F 0).map_isZero (isZero_zero _)⟩

open Function

theorem rep_prev (x : Live X n) (y : Live Y n)
    (surj : Surjective (F.map (X := X.val n) (Y := Y.val n)))
    {u : X.val (n+1) ⟶ Y.val (n+1)} (r : Rep f u) :
    ∃ t : X.val n ⟶ Y.val n, Rep f t := by
  have := y n le_rfl
  obtain ⟨t, h⟩ := surj (X.go n ≫ u ≫ inv (Y.go n))
  obtain ⟨g, s⟩ := lift x y t
  exact ⟨t, (r.eq (s.next (by simp [h])) rfl).symm ▸ s⟩

theorem exists_rep (x : Live X n) (y : Live Y n)
    (surj : ∀ i, n ≤ i → Surjective (F.map (X := X.val i) (Y := Y.val i)))
    (f : X ⟶ Y) : ∃ t : X.val n ⟶ Y.val n, Rep f t := by
  obtain ⟨m, l, r⟩ := ((eventually_ge_atTop n).and (rep f)).exists
  revert r
  generalize atN f m = u
  induction m, l using Nat.le_induction with
  | base => exact fun r => ⟨_, r⟩
  | succ m l ih =>
    intro r
    obtain ⟨_, t⟩ := rep_prev (x.inc l) (y.inc l) (surj m l) r
    exact ih _ t

omit [Preadditive C] in
theorem Rep.unique {u v : X.val n ⟶ Y.val n} (r : Rep f u) (s : Rep f v)
    (inj : ∀ i, n ≤ i → Injective (F.map (X := X.val i) (Y := Y.val i))) : u = v := by
  obtain ⟨a, ra, ta, rfl⟩ := r.extend
  obtain ⟨b, rb, tb, rfl⟩ := s.extend
  obtain ⟨m, l, e⟩ := ((eventually_ge_atTop n).and ((ta.eq_iff tb).mp rfl)).exists
  induction m, l using Nat.le_induction with
  | base => exact e
  | succ m l ih =>
    apply ih
    apply inj m l
    have := r.tgt m l
    rw [← cancel_mono (Y.go m), ra _ l, rb _ l, e]

section

variable (P : C → Prop)
  (iso : ∀ {x y : C}, (x ≅ y) → P x → P y)
  (step : ∀ x, P x → P (F.obj x))
include iso step

omit [Preadditive C] in
theorem Live.prop (v : Live X n) (h : P (X.val n)) (m : ℕ) (l : n ≤ m) : P (X.val m) := by
  induction m, l using Nat.le_induction with
  | base => exact h
  | succ m l ih =>
    have := v m l
    exact iso (asIso (X.go m)) (step _ ih)

theorem inc_prop {x : C} (h : P x) (m : ℕ) (l : n ≤ m) :
    P (((inc F n).obj x).val m) :=
  (live_inc F n x).prop P iso step (iso (atInc F n x).symm h) m l

theorem inc_ff
    (ff : ∀ x y, P x → P y → Bijective (F.map (X := x) (Y := y)))
    (n : ℕ) {x y : C} (p : P x) (q : P y) :
    Bijective ((inc F n).map (X := x) (Y := y)) := by
  have t m (l : n ≤ m) := ff _ _ (inc_prop P iso step p m l) (inc_prop P iso step q m l)
  constructor
  · intro f g e
    have u := (rep_inc F n f).unique (e.symm ▸ rep_inc F n g) (fun _ l => (t _ l).1)
    exact (cancel_mono _).mp ((cancel_epi _).mp u)
  · intro g
    obtain ⟨w, r⟩ := exists_rep (live_inc F n x) (live_inc F n y) (fun _ l => (t _ l).2) g
    exact ⟨(atInc F n x).inv ≫ w ≫ (atInc F n y).hom, (rep_inc F n _).eq r (by simp)⟩

end

/-- Compatible functionals on all sufficiently late stages evaluate on germs. -/
def Compatible (n : ℕ) {D : Type*}
    (f : ∀ i, n ≤ i → (X.val i ⟶ Y.val i) → D) : Prop :=
  ∀ i (l : n ≤ i) u v, F.map u ≫ Y.go i = X.go i ≫ v →
    f i l u = f (i+1) (l.trans (Nat.le_succ i)) v

variable {D : Type*} {c : ∀ i, n ≤ i → (X.val i ⟶ Y.val i) → D}

omit [Preadditive C] in
private theorem compat_eventual (h : Compatible n c)
    {i} (l : n ≤ i) {u : X.val i ⟶ Y.val i} (r : Rep f u) :
    ∀ᶠ j in atTop, ∃ l' : n ≤ j, c i l u = c j l' (atN f j) := by
  obtain ⟨a, ra, ta, rfl⟩ := r.extend
  suffices t : ∀ j (s : i ≤ j), c i l (a i) = c j (l.trans s) (a j) by
    filter_upwards [ta, eventually_ge_atTop i] with j e s
    exact ⟨_, by rw [e]; exact t j s⟩
  intro j s
  induction j, s using Nat.le_induction with
  | base => rfl
  | succ j s ih => exact ih.trans (h _ _ _ _ (ra j s))

omit [Preadditive C] in
theorem Compatible.eval (h : Compatible n c) :
    ∃! φ : (X ⟶ Y) → D, ∀ f i (l : n ≤ i) u, Rep f u → φ f = c i l u := by
  choose j le r using fun f : X ⟶ Y => ((eventually_ge_atTop n).and (rep f)).exists
  refine ⟨fun f => c (j f) (le f) (atN f (j f)), fun f i l u a => ?_, ?_⟩
  · obtain ⟨m, ⟨_, e⟩, _, d⟩ :=
      ((compat_eventual h (le f) (r f)).and (compat_eventual h l a)).exists
    exact e.trans d.symm
  · exact fun φ q => funext fun f => q f _ (le f) _ (r f)

/-- Hom in the stable category is the sequential colimit described
on representatives. This expresses the usual denominator rule. In
particular the objects `(inc F n).obj x` are symbols x / Fⁿ, live at n
and giving all isomorphism classes as n, x vary (`live_iso`). At stage n the
value is x via `atInc`, and at subsequent stages we apply F iteratively:
`go` is an iso throughout. For two such symbols with possibly distinct
denominators, take any n where both are live. Hom is the colimit of Hom
at the stages i ≥ n with transition u ↦ F u transported along `go`.
The injection (colimit leg) sends u to the morphism represented by u;
composition and identities on representatives are computed by the
`Rep` lemmas. -/
theorem hom_colimit (x : Live X n) (y : Live Y n) (D : Type*) :
    ∃ inj : ∀ i, n ≤ i → (X.val i ⟶ Y.val i) → (X ⟶ Y),
      (∀ i l u, Rep (inj i l u) u) ∧
      Compatible n inj ∧
      ∀ c : ∀ i, n ≤ i → (X.val i ⟶ Y.val i) → D, Compatible n c →
        ∃! φ : (X ⟶ Y) → D, ∀ i l u, φ (inj i l u) = c i l u := by
  choose inj h using fun _ l => lift (x.inc l) (y.inc l)
  refine ⟨inj, h, fun i l u v e => ((h i l u).next e).eq (h ..) rfl, fun c a => ?_⟩
  obtain ⟨φ, p, w⟩ := a.eval
  exact ⟨φ, fun i l u => p _ i l u (h i l u),
    fun ψ q => w ψ fun f i l u r => by rw [r.eq (h i l u) rfl]; exact q i l u⟩

end Tail

end OAI.NumberTheory.Transcendence.MixedTate.MT
