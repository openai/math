module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Sprout

/-!
# Display through a holder

The short lamp cost of a directed defect is bounded by the gadget gap of
salable representatives, scaled by the width. The relation `Shows` displays
a battery cut, `Frames` displays an entire panel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Pillar Supply
open scoped Ac

namespace Holders

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
variable {s : Station I} {U : UFrame I} {x y w : Qty}

section
variable {B : Bench} {q : Lamp B} {r : Holder q}

private theorem defect_size {X : q.C} (a b : Sb X) : len _ (a.defect b) =
    (len q.C).sb a - (len q.C).sb (a ⊓ b) := by
  have t := (len q.C).sb_push_add b.proj a
  rw [Sb.ker_proj] at t
  exact eq_sub_of_add_eq t

theorem erase_period {X : q.C} (a b : Sb X) :
    q.ν (a.defect ((q.τ.app X).push a ⊔ b)) = q.ν (a.defect b) := by
  have e (x y : Sb X) :
      len q.C (x.defect y) = (len q.C).sb (x ⊔ y) - (len q.C).sb y := by
    rw [defect_size]
    linarith [(len q.C).modular x y]
  have l : (q.τ.app X).push a ≤ a := by
    calc
      _ = (q.τ.app X).push (a.incl.push ⊤) := by rw [Mor.push_top, a.range_incl]
      _ = a.incl.push ((q.τ.app _).push ⊤) := by
        erw [← Mor.seq_push, ← Mor.seq_push]
        exact congrArg (fun f => Mor.push f ⊤) (q.τ.natural _)
      _ ≤ a.incl.push ⊤ := Mor.push_mono _ le_top
      _ = _ := by rw [Mor.push_top, a.range_incl]
  simp only [Lamp.ν_defect,e]
  rw [← sup_assoc a, sup_eq_left.mpr l, sup_left_idem]
  ring

theorem erase_ble {X : ∀ i, (p i).C} {a b : ∀ i, Sb (X i)} {m}
    (h : Ble s p m a (fun i => ((p i).τ.app _).push (a i) ⊔ b i)) :
    Ble s p m a b :=
  Tendsto.congr (fun i => congrArg (· / _) (erase_period (a i) (b i))) h

theorem show_bound (v : r.Valid) {X : B.N} {a b : r.c.Cut X} (l : r.sal a) (m : r.sal b) :
    q.ν ((r.showCut a).defect (r.showCut b)) ≤ gap a b / r.width := by
  have hn (d : q.C) : q.ν d ≤ q.factor * len q.C d :=
    mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left ((len q.C).sb_nonneg _)).trans_eq ((len q.C).sb_add_quot _))
      q.pos.le
  refine (hn _).trans_eq ?_
  rw [defect_size, mul_sub, ← v.inf l m, v.length l, v.length (r.shelf.inf l m), ← sub_div]
  rfl

end

def Shows (h : Holders p) (U : UFrame I) {X : Battery M}
    (A : h.Cuts X) (a : ∀ i, (p i).Cut (X i)) : Prop :=
  ∀ᶠ i in U.f, (h i).Valid ∧ (h i).sal (A i) ∧ (h i).showCut (A i) = a i

section

variable {X Y : Battery M} {A D : h.Cuts X} {a d : ∀ i, (p i).Cut (X i)} {m : I → Marker}

theorem Shows.bound (l : h.Shows s.U A a) (k : h.Shows s.U D d) (m) :
    ∀ᶠ i in s.U.f, (p i).ν ((a i).defect (d i)) / s.unit m i ≤
      gap (A i) (D i) / (h.cash s m).unit i := by
  filter_upwards [l,k] with i x y
  rw [cash_unit, div_mul_eq_div_div, ← x.2.2, ← y.2.2]
  exact div_le_div_of_nonneg_right (show_bound x.1 x.2.1 y.2.1) (Scale.unit_pos ..).le

set_option backward.isDefEq.respectTransparency.types false in
theorem Shows.ble (l : h.Shows s.U A a) (k : h.Shows s.U D d) (z : (h.cash s m).Light A D) :
    Ble s p m a d := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z ?_ (l.bound k m)
  exact .of_forall fun i => div_nonneg (mul_nonneg (p i).pos.le ((len _).nonneg _))
    (Scale.unit_pos ..).le

theorem shows_top (v : h.Valid U) : h.Shows U (X := X) (fun _ => ⊤) (fun _ => ⊤) :=
  v.mono fun i hv => ⟨hv, (h i).shelf.top _, hv.top _⟩

theorem Shows.inf (l : h.Shows U A a) (k : h.Shows U D d) :
    h.Shows U (fun i => A i ⊓ D i) (fun i => a i ⊓ d i) := by
  filter_upwards [l,k] with i x y
  rw [← x.2.2, ← y.2.2]
  exact ⟨x.1, (h i).shelf.inf x.2.1 y.2.1, x.1.inf x.2.1 y.2.1⟩

theorem shows_inf (v : h.Valid U) {J : Type*} (t : Finset J)
    {B : ∀ i, J → (h i).c.Cut (X i)} {b : ∀ i, J → (p i).Cut (X i)}
    (l : ∀ j, h.Shows U (fun i => B i j) (fun i => b i j)) :
    h.Shows U (fun i => t.inf (B i)) (fun i => t.inf (b i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.inf_empty] using shows_top (X := X) v
  | @insert j t _ ih => simpa only [Finset.inf_insert] using (l j).inf ih

theorem shows_bot (v : h.Valid U) : h.Shows U (X := X) (fun _ => ⊥) (fun _ => ⊥) :=
  v.mono fun i hv => ⟨hv, (h i).shelf.bot _, hv.bot _⟩

theorem Shows.sup (l : h.Shows U A a) (k : h.Shows U D d) :
    h.Shows U (fun i => A i ⊔ D i) (fun i => a i ⊔ d i) := by
  filter_upwards [l,k] with i x y
  rw [← x.2.2, ← y.2.2]
  exact ⟨x.1, (h i).shelf.sup x.2.1 y.2.1, x.1.sup x.2.1 y.2.1⟩

theorem shows_sup (v : h.Valid U) {J : Type*} (t : Finset J)
    {B : ∀ i, J → (h i).c.Cut (X i)} {b : ∀ i, J → (p i).Cut (X i)}
    (l : ∀ j, h.Shows U (fun i => B i j) (fun i => b i j)) :
    h.Shows U (fun i => t.sup (B i)) (fun i => t.sup (b i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using shows_bot (X := X) v
  | @insert j t _ ih => simpa only [Finset.sup_insert] using (l j).sup ih

def translate (h : Holders p) (b : ℝ) : Scalars p :=
  fun i => (h i).alpha ((h i).width * b)

theorem compat_translate (v : h.Valid s.U) (b : ℝ) : Compat s (h.translate b) :=
  v.mono fun _ x => x.compat _

theorem Shows.map (l : h.Shows U A a) (f : ∀ i, Mor (X i) (Y i)) :
    h.Shows U (fun i => (h i).c.map (f i) (A i))
      (fun i => ((p i).eval.map (f i)).push (a i)) := by
  filter_upwards [l] with i x
  rw [← x.2.2]
  exact ⟨x.1, (h i).shelf.map _ x.2.1, x.1.map _ x.2.1⟩

theorem Shows.comap (l : h.Shows U A a) (f : ∀ i, Mor (Y i) (X i)) :
    h.Shows U (fun i => (h i).c.comap (f i) (A i))
      (fun i => ((p i).eval.map (f i)).pull (a i)) := by
  filter_upwards [l] with i x
  rw [← x.2.2]
  exact ⟨x.1, (h i).shelf.comap _ x.2.1, x.1.comap _ x.2.1⟩

theorem Shows.push (l : h.Shows U A a) (b : ℝ) :
    h.Shows U (h.push b A)
      (fun i => ((h.translate b i).app _).push (a i)) := by
  filter_upwards [l] with i x
  rw [← x.2.2]
  exact ⟨x.1, x.1.sal_push _ x.2.1, x.1.push _ x.2.1⟩

theorem Shows.pull (l : h.Shows U A a) (b : ℝ) :
    h.Shows U (h.pull b A)
      (fun i => ((h.translate b i).app _).pull (a i)) := by
  filter_upwards [l] with i x
  rw [← x.2.2]
  exact ⟨x.1, x.1.sal_pull _ x.2.1, x.1.pull _ x.2.1⟩

theorem Shows.wr (l : h.Shows U A a) (Z : Battery M) :
    h.Shows U (X := fun i => X i ⊗ₒ Z i) (fun i => (h i).c.wr (A i) (Z i))
      (fun i => (p i).wr (a i) (Z i)) := by
  filter_upwards [l] with i x
  rw [← x.2.2]
  exact ⟨x.1, (h i).shelf.wr x.2.1 _, x.1.wr _ x.2.1⟩

end

/-- Exhibits a plate as display, in the gear window. -/
def Frames (h : Holders p) (U : UFrame I) (P : h.Panel) (q : Plate p) :=
  ∀ A, h.Shows U (P.on A) (fun i => q.cut i (A i))

variable {P Q : h.Panel} {r t : Plate p}

theorem Frames.valid (a : h.Frames U P r) : h.Valid U :=
  (a (fun _ => ∅)).mono fun _ x => x.1

theorem frames (v : h.Valid U) (a : P.Sal U) : h.Frames U P P.screen :=
  fun _ => (v.and a).mono fun _ x => ⟨x.1, x.2 _, rfl⟩

theorem Frames.wr (a : h.Frames U P r) (A) (E) :
    h.Shows U (P.withWr A E) (fun i => r.wr i (A i) (E i)) := (a A).wr E

theorem Below.ordLE (z : h.Below s x P Q) (a : h.Frames s.U P r) (b : h.Frames s.U Q t) :
    OrdLE s x r t := fun A _ m => (a A).ble (b A) (z _ _ m)

theorem UpTo.ord {δ} (z : h.UpTo s x P Q δ) (a : h.Frames s.U P r) (b : h.Frames s.U Q t) :
    OrdLEUpTo s x r t δ := by
  intro A m k
  filter_upwards [(a A).bound (s := s) (b A) m, z _ _ k] with i ha hb using ha.trans hb

theorem frames_top (v : h.Valid U) : h.Frames U ⊤ ⊤ :=
  fun _ => shows_top v

theorem Frames.inf (a : h.Frames U P r) (b : h.Frames U Q t) :
    h.Frames U (P ⊓ Q) (r ⊓ t) := fun _ => (a _).inf (b _)

theorem frames_bot (v : h.Valid U) : h.Frames U ⊥ ⊥ :=
  fun _ => shows_bot v

theorem Frames.sup (a : h.Frames U P r) (b : h.Frames U Q t) :
    h.Frames U (P ⊔ Q) (r ⊔ t) := fun _ => (a _).sup (b _)

def Panel.push (P : h.Panel) (c : ℝ) : h.Panel :=
  fun i A => (tau ((h i).width * c) _).push (P.cut i A)

theorem Frames.push (a : h.Frames U P r) (c : ℝ) :
    h.Frames U (P.push c) (r.push (h.translate c)) := fun _ => (a _).push c

theorem Panel.Sal.push (a : P.Sal U) (v : h.Valid U) (c : ℝ) : (P.push c).Sal U :=
  (a.and v).mono fun _ x _ => x.2.sal_push _ (x.1 _)

def Panel.pull (P : h.Panel) (c : ℝ) : h.Panel :=
  fun i A => (tau ((h i).width * c) _).pull (P.cut i A)

theorem Frames.pull (a : h.Frames U P r) (c : ℝ) :
    h.Frames U (P.pull c) (r.pull (h.translate c)) := fun _ => (a _).pull c

theorem Panel.Sal.pull (a : P.Sal U) (v : h.Valid U) (c : ℝ) : (P.pull c).Sal U :=
  (a.and v).mono fun _ x _ => x.2.sal_pull _ (x.1 _)

@[simp] theorem push_zero {X : Battery M} (A : h.Cuts X) : h.push 0 A = A := by
  funext
  simp [push, tau_zero]

variable {E : Battery M} {Y : I → Tokens} {f : StepOp Y E}

theorem Pay.ord (z : h.Pay s x P Q f)
    (a : h.Frames s.U P r) (b : h.Frames s.U Q t) : OrdPay s x r t f := by
  intro A m c d
  exact ((a.wr A E).map (fun i => f.act i (A i) (A i ∪ Y i))).ble (b.wr _ _) (z _ _ c d)

theorem PullOne.ord (z : h.PullOne s x P Q f)
    (a : h.Frames s.U P r) (b : h.Frames s.U Q t) : OrdPull s x r t f := by
  intro A m c d
  apply ((b.wr (fun i => A i ∪ Y i) E).comap (fun i => f.act i (A i) _)).ble (a.wr A E)
  simpa only [push_zero] using (z _ _ c d).pull 0 le_rfl

variable {R S : h.Panel} {u v : Plate p}

theorem RaisesOne.ord (z : h.RaisesOne s x y P Q R S Y)
    (a : h.Frames s.U P r) (b : h.Frames s.U Q t)
    (c : h.Frames s.U R u) (d : h.Frames s.U S v) : Raise s x y r t u v Y := by
  obtain ⟨E,f,k,l,m⟩ := z
  exact ⟨E,f,k,l.ord a c,m.ord b d⟩

variable {n : ℕ} {Z : Fin n → I → Tokens} {g : ∀ j, StepOp (Z j) E}

theorem Pull.ord (z : h.Pull s x P Q g)
    (a : h.Frames s.U P r) (b : h.Frames s.U Q t) : JointPull s x r t g := by
  intro A m c d
  have l := (z _ _ c d).pull 0 le_rfl
  simp only [push_zero] at l
  refine Shows.ble ?_ (a.wr A E) l
  refine shows_inf a.valid _ fun j => ?_
  exact (b.wr (fun i => A i ∪ Z j i) E).comap (fun i => (g j).act i (A i) _)

theorem Raises.ord (z : h.Raises s x y P Q R S Z)
    (a : h.Frames s.U P r) (b : h.Frames s.U Q t)
    (c : h.Frames s.U R u) (d : h.Frames s.U S v) : JointRaise s x y r t u v Z := by
  obtain ⟨E,f,k,l,m⟩ := z
  exact ⟨E,f,k,fun j => (l j).ord a c,m.ord b d⟩

theorem Generates.ord (z : h.Generates s x P Q g)
    (a : h.Frames s.U P r) (b : h.Frames s.U Q t) : Generate s x r t g := by
  intro A m c d
  have l := b.wr (fun i => A i ∪ full Z i) E
  apply erase_ble
  refine l.ble (Shows.sup ?_ ?_) (z.2 _ _ c d)
  · filter_upwards [l.push 1,z.1] with i hi ht
    change h.translate 1 i = _ at ht
    rwa [ht] at hi
  refine shows_sup a.valid _ fun j => ?_
  exact (a.wr (fun i => A i ∪ partialAt Z j i) E).map
    (fun i => (g j).act i _ (A i ∪ full Z i))

theorem Peeling.ord {R' S' u' v' k} (z : h.Peeling s x y P Q R S R' S' w k n)
    (a : h.Frames s.U P r) (b : h.Frames s.U Q t)
    (c : h.Frames s.U R u) (d : h.Frames s.U S v)
    (a' : h.Frames s.U R' u') (b' : h.Frames s.U S' v') :
    Peels s x y r t u v u' v' w k n := by
  intro Y hy hy'
  obtain ⟨z,hf⟩ := z Y hy hy'
  refine ⟨z.ord a b c d, fun j => ?_⟩
  obtain ⟨E,f,k,l,m⟩ := hf j
  exact ⟨E,f,k,l.ord a' c, fun j => (m j).ord b' d⟩

theorem Frames.ordLE (a : h.Frames s.U P r) (b : h.Frames s.U P t) : OrdLE s x r t :=
  Below.refl.ordLE a b

theorem Weeds.ord (z : h.Weeds s x y P Q)
    (a : h.Frames s.U P r) (b : h.Frames s.U Q t) : Squeeze s x y r t := by
  induction z generalizing r t with
  | top => exact .mono (a.ordLE a) .top ((frames_top a.valid).ordLE b)
  | mono R S c d l m _ ih =>
    exact .mono (l.ordLE a (frames a.valid c)) (ih (frames a.valid c) (frames a.valid d))
      (m.ordLE (frames a.valid d) b)
  | limit R S c d _ ih =>
    exact .limit (fun δ => (R δ).screen) (fun δ => (S δ).screen)
      (fun _ e => (c _ e).2.ord a (frames a.valid (c _ e).1))
      (fun _ e => (d _ e).2.ord (frames a.valid (d _ e).1) b)
      (fun _ e => ih _ e (frames a.valid (c _ e).1) (frames a.valid (d _ e).1))
  | raise k _ _ c d hw z _ ih =>
    exact .raisePack k hw (fun _ l => (z _ l).ord a b (frames a.valid c) (frames a.valid d))
      (ih (frames a.valid c) (frames a.valid d))
  | peel k n _ _ _ _ c d c' d' hw z _ ih =>
    exact .peelPack k n hw (z.ord a b (frames a.valid c) (frames a.valid d)
      (frames a.valid c') (frames a.valid d')) (ih (frames a.valid c') (frames a.valid d'))

theorem Green.squeeze (z : h.Green s P) (v : h.Valid s.U)
    (hx : s.F.White x) (hy : s.F.White y) : Squeeze s x y P.screen P.screen :=
  (z.weeds _ _ hx hy).ord (frames v z.sal) (frames v z.sal)

end Holders

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
