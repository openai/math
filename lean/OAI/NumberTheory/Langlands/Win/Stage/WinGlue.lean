module

public import OAI.NumberTheory.Langlands.BTBasic
public import OAI.NumberTheory.Langlands.Win.Clock.WinClock
public import OAI.NumberTheory.Langlands.LengthRanked
public import Mathlib.Order.DirectedInverseSystem
public import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
# Gluing bounded windows

The ranked lattice for an exact length window with a clock is a direct limit of
its subobject lattices. Embed the [a,b] lattice into the [d,e] lattice by pushing
(on the right) to [a,e], then pulling (on the left). We allow degenerate windows
throughout; the indexing order requires max a b ≤ max d e in addition to the
usual d ≤ a and b ≤ e.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {X : Win C}

structure Stage (X : Win C) where
  rate : ℝ
  law : Law X rate
  clock : Clock X

namespace Stage

structure Box where
  a : ℝ
  b : ℝ

instance : Preorder Box where
  le i j := j.a ≤ i.a ∧ i.b ≤ j.b ∧ max i.a i.b ≤ max j.a j.b
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩

instance : IsDirectedOrder Box where
  directed i j := by
    have l := le_max_left (max i.a i.b) (max j.a j.b)
    have r := le_max_right (max i.a i.b) (max j.a j.b)
    exact ⟨⟨min i.a j.a, _⟩,
      ⟨min_le_left .., (le_max_right ..).trans l, l.trans (le_max_right ..)⟩,
      min_le_right .., (le_max_right ..).trans r, r.trans (le_max_right ..)⟩

variable (t : Stage X)

/-- Enlarge a window. -/
@[instance_reducible] def widen (i j : Box) (h : i ≤ j) :
    Sb (X i.a i.b) ↪o Sb (X j.a j.b) :=
  OrderEmbedding.ofMapLEIff
    (fun U => (X.ch j.a j.b i.a j.b).pull ((X.ch i.a i.b i.a j.b).push U))
    (fun _ _ => (t.law.epic h.1 j.b).pull_le_pull.trans (t.law.monic i.a h.2.1).push_le_push)

theorem rk_widen (i j : Box) (h : i ≤ j) (U) :
    t.rate * i.a + rk U = t.rate * j.a + rk (t.widen i j h U) := by
  have e : (len C).sb (X.ch j.a j.b i.a j.b).ker = (i.a - j.a) * t.rate := by
    rcases le_max_iff.mp ((le_max_left ..).trans h.2.2) with p|p
    · rw [le_antisymm p h.1]
      simp
    · have k := t.law.cut h.1 p
      rw [← k.exact.range]
      exact ((len C).rk_monic k.monic).trans (t.law.len h.1)
  change _ = _ + (len C).sb ((X.ch ..).pull ((X.ch ..).push U))
  rw [Length.sb_pull, e, (t.law.epic h.1 _).range, inf_top_eq,
    Length.sb_push_monic _ (t.law.monic i.a h.2.1), Sb.rk_eq]
  ring

instance : DirectedSystem (fun i : Box => Sb (X i.a i.b)) (t.widen · · ·) where
  map_self i U := by
    change (X.ch ..).pull ((X.ch ..).push U) = U
    simp
  map_map k j i h l U := by
    apply eq_of_le_of_rk_ge
    · change (X.ch ..).pull ((X.ch ..).push ((X.ch ..).pull ((X.ch ..).push U))) ≤
        (X.ch k.a k.b i.a k.b).pull ((X.ch ..).push U)
      rw [← X.ch_trans l.1 le_rfl h.1 le_rfl, Mor.seq_pull]
      apply Mor.pull_mono
      rw [← Mor.push_le_iff, ← Mor.seq_push, X.ch_trans le_rfl l.2.1 h.1 le_rfl,
        ← X.ch_trans h.1 le_rfl le_rfl l.2.1, Mor.seq_push,
        (t.law.epic h.1 _).push_pull, ← Mor.seq_push, X.ch_trans le_rfl h.2.1 le_rfl l.2.1]
    · rw [← add_le_add_iff_left (t.rate * k.a), ← t.rk_widen, ← t.rk_widen, ← t.rk_widen]

def Ground := DirectLimit (fun i : Box => Sb (X i.a i.b)) t.widen

def send {a b} (U : Sb (X a b)) : t.Ground := ⟦⟨⟨a, b⟩, U⟩⟧

@[elab_as_elim]
theorem ind {P : t.Ground → Prop} (h : ∀ {a b} (U : Sb (X a b)), P (t.send U)) :
    ∀ x, P x :=
  DirectLimit.induction t.widen (fun _ U => h U)

@[elab_as_elim]
theorem ind₂ {P : t.Ground → t.Ground → Prop}
    (h : ∀ {a b} (U V : Sb (X a b)), P (t.send U) (t.send V)) :
    ∀ x y, P x y :=
  DirectLimit.induction₂ t.widen (fun _ U V => h U V)

@[elab_as_elim]
theorem ind₃ {P : t.Ground → t.Ground → t.Ground → Prop}
    (h : ∀ {a b} (U V W : Sb (X a b)), P (t.send U) (t.send V) (t.send W)) :
    ∀ x y z, P x y z :=
  DirectLimit.induction₃ t.widen (fun _ U V W => h U V W)

@[simp] theorem send_widen (i j : Box) (h : i ≤ j) (U) :
    t.send (t.widen i j h U) = t.send U := DirectLimit.mk_apply ..

instance : LE t.Ground :=
  ⟨DirectLimit.lift₂ t.widen t.widen (fun _ => (· ≤ ·))
    fun i j h _ _ => propext (t.widen i j h).le_iff_le.symm⟩

variable {a b : ℝ}

@[simp] theorem send_le {U V : Sb (X a b)} : t.send U ≤ t.send V ↔ U ≤ V :=
  iff_of_eq (DirectLimit.lift₂_def ..)

instance : PartialOrder t.Ground where
  le_refl := t.ind fun _ => t.send_le.mpr le_rfl
  le_trans := t.ind₃ fun _ _ _ h k => t.send_le.mpr ((t.send_le.mp h).trans (t.send_le.mp k))
  le_antisymm := t.ind₂ fun _ _ h k => congrArg _ (le_antisymm (t.send_le.mp h) (t.send_le.mp k))

section

local instance : Max t.Ground :=
  ⟨DirectLimit.map₂ t.widen t.widen t.widen (fun _ => (· ⊔ ·)) fun i j h U V => by
    change (X.ch ..).pull ((X.ch ..).push _) = _
    rw [Mor.push_sup, (t.law.epic h.1 _).pull_sup]
    rfl⟩

local instance : Min t.Ground :=
  ⟨DirectLimit.map₂ t.widen t.widen t.widen (fun _ => (· ⊓ ·)) fun i j h U V => by
    change (X.ch ..).pull ((X.ch ..).push _) = _
    rw [(t.law.monic _ h.2.1).push_inf, Mor.pull_inf]
    rfl⟩

@[local simp] theorem sup_send' (U V : Sb (X a b)) :
    t.send U ⊔ t.send V = t.send (U ⊔ V) := DirectLimit.map₂_def ..

@[local simp] theorem inf_send' (U V : Sb (X a b)) :
    t.send U ⊓ t.send V = t.send (U ⊓ V) := DirectLimit.map₂_def ..

instance : Lattice t.Ground where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left := t.ind₂ fun _ _ => by simp
  le_sup_right := t.ind₂ fun _ _ => by simp
  sup_le := t.ind₃ fun _ _ _ => by simp; tauto
  inf_le_left := t.ind₂ fun _ _ => by simp
  inf_le_right := t.ind₂ fun _ _ => by simp
  le_inf := t.ind₃ fun _ _ _ => by simp; tauto

end

@[simp] theorem sup_send (U V : Sb (X a b)) :
    t.send U ⊔ t.send V = t.send (U ⊔ V) := t.sup_send' U V

@[simp] theorem inf_send (U V : Sb (X a b)) :
    t.send U ⊓ t.send V = t.send (U ⊓ V) := t.inf_send' U V

def rank : t.Ground → ℝ :=
  DirectLimit.lift t.widen (fun i U => t.rate * i.a + rk U) t.rk_widen

instance : Ranked t.Ground where
  rk := t.rank
  rk_strictMono := by
    intro x y
    induction x, y using t.ind₂ with
    | _ U V =>
      rw [lt_iff_le_not_ge, send_le, send_le, ← lt_iff_le_not_ge]
      exact fun h => add_lt_add_right (rk_strictMono h) _
  rk_sup_add_rk_inf := t.ind₂ fun U V => by
    rw [sup_send, inf_send]
    change (_ + rk (U ⊔ V)) + (_ + rk (U ⊓ V)) = (_ + rk U) + (_ + rk V)
    linarith [rk_sup_add_rk_inf U V]

@[simp] theorem rk_send (U : Sb (X a b)) : rk (t.send U) = t.rate * a + rk U := rfl

/-- Widen identifies onto an interval. -/
theorem widen_surj (i j) (h : i ≤ j) (V)
    (l : t.widen i j h ⊥ ≤ V) (u : V ≤ t.widen i j h ⊤) :
    ∃ U, t.widen i j h U = V := by
  let f := X.ch i.a i.b i.a j.b
  let g := X.ch j.a j.b i.a j.b
  change g.pull (f.push ⊥) ≤ V at l
  change V ≤ g.pull (f.push ⊤) at u
  rw [Mor.push_bot, Mor.pull_bot] at l
  rw [Mor.push_top, ← Mor.push_le_iff] at u
  refine ⟨f.pull (g.push V), ?_⟩
  change g.pull (f.push _) = V
  rw [Mor.push_pull, inf_eq_left.mpr u, Mor.pull_push, sup_eq_left.mpr l]

theorem send_surj (x)
    (l : t.send (⊥ : Sb (X a b)) ≤ x) (u : x ≤ t.send (⊤ : Sb (X a b))) :
    ∃ U : Sb (X a b), t.send U = x := by
  induction x using t.ind with
  | @h c d V =>
    obtain ⟨j, h, k⟩ := exists_ge_ge (Box.mk a b) ⟨c, d⟩
    rw [← t.send_widen _ _ h, ← t.send_widen _ _ k, t.send_le] at l u
    obtain ⟨U, eq⟩ := t.widen_surj _ _ h _ l u
    exact ⟨U, by rw [← t.send_widen _ _ h, eq, send_widen]⟩

variable {d e : ℝ}

def scalar (a : ℝ) : t.Ground := t.send (⊥ : Sb (X a a))

instance : Zero t.Ground := ⟨t.scalar 0⟩

theorem send_right (h : b ≤ e) (U) :
    t.send ((X.ch a b a e).push U) = t.send U := by
  have w := t.send_widen ⟨a, b⟩ ⟨a, e⟩ ⟨le_rfl, h, max_le_max le_rfl h⟩ U
  change t.send ((X.ch a e a e).pull _) = _ at w
  simpa only [Ac.Obj.ch_self, Mor.aid_pull] using w

theorem send_left (h : a ≤ d) (k : d ≤ b) (U) :
    t.send ((X.ch a b d b).pull U) = t.send U := by
  have w := t.send_widen ⟨d, b⟩ ⟨a, b⟩
    ⟨h, le_rfl, (max_le k le_rfl).trans (le_max_right ..)⟩ U
  change t.send ((X.ch ..).pull ((X.ch d b d b).push U)) = _ at w
  simpa only [Ac.Obj.ch_self, Mor.aid_push] using w

@[simp] theorem send_bot (a b) : t.send (⊥ : Sb (X a b)) = t.scalar a := by
  unfold scalar
  rw [← t.send_right (le_max_right a b), ← t.send_right (le_max_left a b) (⊥ : Sb (X a a)),
    Mor.push_bot, Mor.push_bot]

theorem send_degen (h : b ≤ a) (U : Sb (X a b)) : t.send U = t.scalar a := by
  rw [← t.send_bot a b]
  apply congrArg
  exact (eq_of_le_of_rk_ge bot_le <|
    calc
      rk U ≤ rk (⊤ : Sb _) := rk_mono le_top
      _ = _ := by rw [Sb.rk_top, Sb.rk_bot, t.law.len_all, max_eq_right, zero_mul]
                  exact sub_nonpos.mpr h).symm

theorem send_top_of_le (h : a ≤ b) : t.send (⊤ : Sb (X a b)) = t.scalar b := by
  rw [← Mor.pull_top (X.ch a b b b), t.send_left h le_rfl]
  exact t.send_degen le_rfl _

@[simp] theorem send_top (a b) : t.send (⊤ : Sb (X a b)) = t.scalar (max a b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h]; exact t.send_top_of_le h
  · rw [max_eq_left h]; exact t.send_degen h _

theorem scalar_mono : Monotone t.scalar := by
  intro a b h
  rw [← t.send_bot a b, ← t.send_top_of_le h]
  exact t.send_le.mpr bot_le

private theorem push_aux (h : a ≤ d) (k : b ≤ e) (l : d ≤ e) (U) :
    t.send ((X.ch a b d e).push U) = t.send U ⊔ t.scalar d := by
  rw [← t.send_left h l, ← X.ch_trans le_rfl k h le_rfl, Mor.seq_push, Mor.pull_push,
    ← sup_send, t.send_right k, ← Mor.pull_bot, t.send_left h l, send_bot]

private theorem pull_aux (h : a ≤ d) (k : b ≤ e) (l : d ≤ e) (m : a ≤ b) (U) :
    t.send ((X.ch a b d e).pull U) = t.send U ⊓ t.scalar b := by
  rw [← t.send_right k, ← X.ch_trans le_rfl k h le_rfl, Mor.seq_pull, Mor.push_pull,
    ← inf_send, t.send_left h l, ← Mor.push_top, t.send_right k, t.send_top_of_le m]

theorem send_push (h : a ≤ d) (k : b ≤ e) (U) :
    t.send ((X.ch a b d e).push U) = t.send U ⊔ t.scalar d := by
  rw [← t.send_right (le_max_right d e), ← Mor.seq_push, X.ch_trans h k le_rfl (le_max_right ..)]
  exact t.push_aux h (k.trans (le_max_right ..)) (le_max_left ..) U

theorem send_pull (h : a ≤ d) (k : b ≤ e) (m : a ≤ b) (U) :
    t.send ((X.ch a b d e).pull U) = t.send U ⊓ t.scalar b := by
  rw [← t.send_right (le_max_right d e) U,
    ← t.pull_aux h (k.trans (le_max_right ..)) (le_max_left ..) m,
    ← X.ch_trans h k le_rfl (le_max_right d e), Mor.seq_pull,
    (t.law.monic _ (le_max_right ..)).pull_push]

def Box.move (s : ℝ) (i : Box) : Box := ⟨i.a + s, i.b + s⟩

theorem Box.move_mono (s : ℝ) : Monotone (Box.move s) := fun _ _ h =>
  ⟨by simpa [move] using h.1, by simpa [move] using h.2.1,
    by simpa [move, ← max_add_add_right] using h.2.2⟩

/-- Translation induced on the colimit. -/
def translate (s : ℝ) : t.Ground → t.Ground :=
  DirectLimit.lift t.widen (fun _ U => t.send (t.clock.move s U)) fun i j h U => by
    change _ = t.send (t.clock.move s ((X.ch ..).pull ((X.ch ..).push U)))
    rw [t.clock.move_pull s h.1 le_rfl, t.clock.move_push s le_rfl h.2.1]
    exact (t.send_widen _ _ (Box.move_mono s h) _).symm

theorem translate_send (s : ℝ) (U : Sb (X a b)) :
    t.translate s (t.send U) = t.send (t.clock.move s U) := rfl

theorem translate_scalar (s a : ℝ) :
    t.translate s (t.scalar a) = t.scalar (a + s) :=
  t.send_degen le_rfl _

private theorem push_eq (h : a = d) (k : b = e) (U) :
    t.send ((X.ch a b d e).push U) = t.send U := by subst d; subst e; simp

theorem translate_translate (s u x) : t.translate u (t.translate s x) = t.translate (s + u) x := by
  induction x using t.ind with
  | _ U =>
    rw [translate_send, translate_send, translate_send, t.clock.move_add,
      t.push_eq (add_assoc ..) (add_assoc ..)]

theorem translate_mono (s) : Monotone (t.translate s) :=
  t.ind₂ fun _ _ h => t.send_le.mpr (t.clock.mono s (t.send_le.mp h))

theorem translate_nonneg {s} (h : 0 ≤ s) (x) : x ≤ t.translate s x := by
  induction x using t.ind with
  | @h a b U =>
    have k := t.send_le.mpr (t.clock.advance s h U)
    rw [t.send_push (by simpa) (by simpa)] at k
    exact le_sup_left.trans k

instance : BT t.Ground :=
  .ofBounded t.rate t.law.nonneg (fun x s => t.translate s x)
    (t.ind fun U => by
      rw [translate_send, t.clock.move_zero, t.push_eq (add_zero _).symm (add_zero _).symm])
    (fun x s u => t.translate_translate s u x)
    (fun {x y s u} h k => (t.translate_mono s h).trans (by
      obtain ⟨v, rfl⟩ := exists_add_of_le k
      rw [← t.translate_translate]
      exact t.translate_nonneg (by simpa using k) _))
    (t.ind fun U s => by
      rw [translate_send, rk_send, rk_send, Sb.rk_eq, t.clock.len_move, Sb.rk_eq]; ring)
    (t.ind₂ fun {a b} U V => by
      refine ⟨max a b - a, ?_⟩
      have h : t.scalar a ≤ t.send V := by rw [← t.send_bot a b]; exact t.send_le.mpr bot_le
      refine le_trans ?_ (t.translate_mono _ h)
      rw [translate_scalar, add_sub_cancel, ← t.send_top a b]
      exact t.send_le.mpr le_top)

theorem shift_send (U : Sb (X a b)) (s : ℝ) :
    BT.shift (t.send U) s = t.send (t.clock.move s U) := t.translate_send ..

theorem shift_origin (s : ℝ) : BT.shift (0 : t.Ground) s = t.scalar s := by
  simpa only [zero_add] using! t.translate_scalar s 0

end Stage
end OAI.NumberTheory.Langlands.Win
