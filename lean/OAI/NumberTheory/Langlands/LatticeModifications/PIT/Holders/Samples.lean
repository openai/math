module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Display
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Wires
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Exact
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Squeeze from finite samples

A finite test detector (depending on width and desired accuracy) suffices.
`Sampled` is the needed quantitative hypothesis, in gear costs. We use
`Secure` for one squeeze conclusion, independently of display representatives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Pillar Supply
open scoped Ac

namespace Holders

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
variable {s : Station I} {U : UFrame I} {x y w : Qty}

variable {J : Type*}

/-- A panel squeezed on display. -/
def Secure (h : Holders p) (s : Station I) (x y : Qty) (P Q : h.Panel) :=
  ∃ a b, h.Frames s.U P a ∧ h.Frames s.U Q b ∧ Squeeze s x y a b

def Panel.meet (F : J → h.Panel) (t : Finset J) : h.Panel :=
  fun i A => t.inf fun j => (F j).cut i A

/-- Finite tests suffice to report membership, to desired error at this width.
Note the same tests work at *all* ordinary marks of the width. -/
def Sampled (h : Holders p) (s : Station I) (x : Qty) (P : h.Panel) (F : J → h.Panel) :=
  ∀ ε > 0, ∃ t, h.UpTo s x (Panel.meet F t) P ε

variable {P Q R : h.Panel} {a b : Plate p}

theorem Secure.ord (z : h.Secure s x y P Q) (l : h.Frames s.U P a) (r : h.Frames s.U Q b) :
    Squeeze s x y a b :=
  let ⟨_,_,l',r',w⟩ := z
  .mono (l.ordLE l') w (r'.ordLE r)

theorem Frames.screen (a' : h.Frames U P a) : h.Frames U P P.screen :=
  fun A => (a' A).mono fun _ ha => ⟨ha.1,ha.2.1,rfl⟩

theorem Secure.screen (z : h.Secure s x y P Q) : Squeeze s x y P.screen Q.screen :=
  z.ord (by obtain ⟨_,_,l,_⟩ := z; exact l.screen)
    (by obtain ⟨_,_,_,r,_⟩ := z; exact r.screen)

theorem Green.secure (z : h.Green s P) (v : h.Valid s.U)
    (hx : s.F.White x) (hy : s.F.White y) : h.Secure s x y P P :=
  ⟨_,_,frames v z.sal,frames v z.sal,z.squeeze v hx hy⟩

theorem Secure.pull (z : h.Secure s x y P Q) (c : ℝ) :
    h.Secure s x y (P.pull c) (Q.pull c) :=
  let ⟨_,_,l,r,w⟩ := z
  ⟨_,_,l.pull c,r.pull c,.pull _ (compat_translate l.valid _) w⟩

theorem Secure.push (z : h.Secure s x y P Q) (c : ℝ) :
    h.Secure s x y (P.push c) (Q.push c) :=
  let ⟨_,_,l,r,w⟩ := z
  ⟨_,_,l.push c,r.push c,.push _ (compat_translate l.valid _) w⟩

theorem Secure.lower (z : h.Secure s x y P Q) (k : h.Below s x R P) (e : R.Sal s.U) :
    h.Secure s x y R Q :=
  let ⟨_,_,l,r,w⟩ := z
  ⟨_,_,frames l.valid e,r,.mono (k.ordLE (frames l.valid e) l) w (r.ordLE r)⟩

theorem Secure.inf (z : h.Secure s x y P Q) (k : h.Secure s x y P R) :
    h.Secure s x y P (Q ⊓ R) :=
  let ⟨_,_,l,r,w⟩ := z
  let ⟨_,_,m,t,u⟩ := k
  ⟨_,_,l,r.inf t,.inf w (.mono (l.ordLE m) u (t.ordLE t))⟩

theorem secure_meet (p : h.Frames s.U P a) {F : J → h.Panel}
    (z : ∀ j, h.Secure s x y P (F j)) (t : Finset J) :
    h.Secure s x y P (Panel.meet F t) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have : Panel.meet F ∅ = ⊤ := by funext i A; unfold Panel.meet; rw [Finset.inf_empty]; rfl
    rw [this]
    exact ⟨_,_,p,frames_top p.valid,.top⟩
  | @insert j t _ ih =>
    have : Panel.meet F (insert j t) = F j ⊓ Panel.meet F t := by
      funext i A
      unfold Panel.meet
      rw [Finset.inf_insert]
      rfl
    rw [this]; exact (z j).inf ih

theorem secure_approx (p : h.Frames s.U P a) (q : h.Frames s.U Q b)
    (z : ∀ ε > 0, ∃ R, h.Secure s x y P R ∧ h.UpTo s y R Q ε) : h.Secure s x y P Q := by
  let : Nonempty h.Panel := ⟨P⟩
  choose! R r using z
  refine ⟨_,_,p,q,.limit (fun _ => a) (fun ε => (R ε).screen)
    (fun ε e => (Below.refl.upTo e).ord p p) (fun ε e => ?_) (fun ε e => ?_)⟩
  · obtain ⟨⟨_,_,_,m,_⟩,k⟩ := r ε e
    exact k.ord m.screen q
  · obtain ⟨⟨_,_,l,m,w⟩,_⟩ := r ε e
    exact .mono (p.ordLE l) w (m.ordLE m.screen)

theorem Sampled.secure (v : h.Valid s.U) (p : P.Sal s.U) {F : J → h.Panel}
    (z : h.Sampled s y P F) (k : ∀ j, h.Secure s x y (F j) (F j))
    (l : ∀ j, h.Below s x P (F j)) : h.Secure s x y P P := by
  apply secure_approx (frames v p) (frames v p)
  intro ε e
  obtain ⟨t,r⟩ := z ε e
  exact ⟨_,secure_meet (frames v p) (fun j => (k j).lower (l j) p) t,r⟩

section

variable {α : I → Type*} [∀ i, Lattice (α i)] [∀ i, Ranked (α i)] [∀ i, OrderTop (α i)]

/-- Finite detector criterion in a single cash. -/
def Reads (c : Cash U) (B : ∀ i, α i) (F : J → ∀ i, α i) :=
  ∀ ε > 0, ∃ t : Finset J, ∀ᶠ i in U.f, gap (t.inf (F · i)) (B i) / c.unit i ≤ ε

theorem Reads.light {c : Cash U} {A B : ∀ i, α i} {F : J → ∀ i, α i}
    (z : Reads c B F) (w : ∀ j, c.Light A (F j)) : c.Light A B := by
  classical
  have wt (t : Finset J) : c.Light A (fun i => t.inf (F · i)) := by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.inf_empty]; exact Cash.light_of_le (.of_forall fun _ => le_top)
    | @insert j t _ ih => simp only [Finset.inf_insert]; exact (w j).inf_right ih
  apply tendsto_order.2
  constructor
  · intro ε e
    exact c.pos.mono fun _ hi => e.trans_le (div_nonneg (gap_nonneg ..) hi.le)
  · intro ε e
    obtain ⟨t,l⟩ := z _ (half_pos e)
    filter_upwards [l,Tendsto.eventually (wt t) (gt_mem_nhds (half_pos e)),c.pos] with i a b p
    refine (div_le_div_of_nonneg_right (gap_triangle (A i) (t.inf (F · i)) (B i)) p.le).trans_lt ?_
    rw [add_div]
    exact (add_lt_add_of_lt_of_le b a).trans_eq (add_halves ε)

end

section

variable {g : Mirror.Gear} {X : g.N}

private theorem wr_meet (F : J → g.c.Cut X) (t : Finset J) (E : g.N) :
    g.c.wr (t.inf F) E = t.inf (fun j => g.c.wr (F j) E) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.inf_empty,Finset.inf_empty,Palet.wr_top]
  | @insert j t _ ih => rw [Finset.inf_insert, Finset.inf_insert, Palet.wr_inf, ih]

private theorem wr_shift (a : ℝ) (A : g.c.Cut X) (E : g.N) :
    g.c.wr ((tau a _).push A) E = (tau a _).push (g.c.wr A E) :=
  g.g.shift_rect ..

private theorem wr_pull (a : ℝ) (A : g.c.Cut X) (E : g.N) :
    g.c.wr ((tau a _).pull A) E = (tau a _).pull (g.c.wr A E) := by
  let B := g.c.wr ((tau a _).pull A) E
  let D := (tau a _).pull (g.c.wr A E)
  have l : B ≤ D := by
    unfold B D
    rw [← Mor.push_le_iff, ← wr_shift]
    exact g.c.wr_mono (by rw [Mor.push_le_iff])
  have d : gap ⊤ B = gap ⊤ D := by
    unfold B D
    rw [← g.c.wr_top, Epic.gap_wr, ← Mor.gap_gc, ← Mor.gap_gc, ← wr_shift, Epic.gap_wr]
  apply le_antisymm l
  apply gap_eq_zero.mp
  rw [gap, inf_eq_right.mpr l]
  rw [gap, gap, top_inf_eq, top_inf_eq] at d
  linarith

end

variable {X E : Battery M} {c : Cash U}

def wr (h : Holders p) (A : h.Cuts X) (E : Battery M) :
    h.Cuts (fun i => X i ⊗ₒ E i) := fun i => (h i).c.wr (A i) (E i)

theorem pull_wr (A : h.Cuts X) (a : ℝ) (E : Battery M) :
    h.pull a (h.wr A E) = h.wr (h.pull a A) E :=
  funext fun i => (wr_pull (g := h.gears i) ..).symm

theorem push_wr (A : h.Cuts X) (a : ℝ) (E : Battery M) :
    h.push a (h.wr A E) = h.wr (h.push a A) E :=
  funext fun i => (wr_shift (g := h.gears i) ..).symm

theorem eq_gap_wr (v : h.Valid U) (u : RankOne M U E) (A B : h.Cuts X) :
    ∀ᶠ i in U.f, gap (h.wr A E i) (h.wr B E i) = gap (A i) (B i) := by
  filter_upwards [v,u] with i vi ui
  have : (h.gears i).c.rank (E i) = 1 := (vi.rank _).trans ui
  refine (Epic.gap_wr (g := h.gears i) (A i) (B i) (E i)).trans ?_
  rw [this,mul_one]

set_option backward.isDefEq.respectTransparency.types false in
theorem light_wr (v : h.Valid U) (u : RankOne M U E)
    {A B : h.Cuts X} (l : c.Light A B) : c.Light (h.wr A E) (h.wr B E) :=
  Cash.light_of_bound l ((eq_gap_wr v u A B).mono fun _ e => e.le)

set_option backward.isDefEq.respectTransparency.types false in
theorem Reads.wr {A : h.Cuts X} {F : J → h.Cuts X}
    (z : Reads c A F) (v : h.Valid U) (u : RankOne M U E) :
    Reads c (h.wr A E) (fun j => h.wr (F j) E) := by
  intro ε e
  obtain ⟨t,l⟩ := z _ e
  refine ⟨t,?_⟩
  let B : h.Cuts X := fun i => t.inf (F · i)
  filter_upwards [l,eq_gap_wr v u B A] with i li g
  have d : h.wr B E i = t.inf (fun j => h.wr (F j) E i) :=
    wr_meet (g := h.gears i) (F · i) _ _
  rw [← d,g]
  exact li

set_option backward.isDefEq.respectTransparency.types false in
theorem Sampled.reads {F : J → h.Panel} (z : h.Sampled s x P F)
    {A m} (a : OrdMark s x A m) :
    Reads (h.cash s m) (P.on A) (fun j => (F j).on A) := by
  intro ε e
  obtain ⟨t,l⟩ := z _ e
  exact ⟨t,l _ _ a⟩

section Report
/-!
For reporting through a movement, suppose source cut A is detected by the
tests “scalar-preimage of Rⱼ”. If the movement's output lands in the desired
target B, it lies in B intersected with any known baseline constraint D
(typically a coupon funded by the movement already starting with no constraint).
It is enough if B ⊓ D satisfies corresponding target tests, and the movement
reports each test. Here the movement can include an arbitrary rank-one battery;
then coupon hypotheses can be stated without it, by flatness.
-/

variable {Y : Battery M}

def check (h : Holders p) (f : ∀ i, Mor (X i) (Y i)) (B : h.Cuts Y) : h.Cuts X :=
  fun i => (h i).c.comap (f i) (B i)

variable (f : ∀ i, Mor (X i) (Y i))

set_option backward.isDefEq.respectTransparency.types false in
theorem light_check {A B : h.Cuts Y} (l : c.Light A B) :
    c.Light (h.check f A) (h.check f B) :=
  Cash.light_of_bound l (.of_forall fun _ => Mor.gap_pull ..)

theorem check_pull (s : ℝ) (B : h.Cuts Y) :
    h.check f (h.pull s B) = h.pull s (h.check f B) := by
  funext i
  unfold check pull Palet.comap
  rw [← Mor.seq_pull, ← tau_nat, Mor.seq_pull]

variable {A : h.Cuts X} {B D : h.Cuts Y} {r : J → ℝ}
    {F : J → h.Cuts X} {G : J → h.Cuts Y}

set_option backward.isDefEq.respectTransparency.types false in
theorem report
    (z : Reads c A (fun j => h.pull (r j) (F j)))
    (base : c.Light (fun _ => ⊤) (h.check f D))
    (t : ∀ j, c.Light (fun i => B i ⊓ D i) (h.pull (r j) (G j)))
    (w : ∀ j, c.Light (h.check f (G j)) (F j)) :
    c.Light (h.check f B) A := by
  have b : c.Light (h.check f B) (h.check f (fun i => B i ⊓ D i)) := by
    have : h.check f (fun i => B i ⊓ D i) =
        fun i => h.check f B i ⊓ h.check f D i := funext fun _ => Mor.pull_inf ..
    rw [this]
    apply Cash.Light.inf_right (.refl _)
    exact (Cash.light_of_le (.of_forall fun _ => le_top)).trans base
  refine z.light fun j => (b.trans (light_check f (t j))).trans ?_
  rw [check_pull]
  exact Cash.light_of_bound (w j) (.of_forall fun _ => Mor.gap_pull ..)

set_option backward.isDefEq.respectTransparency.types false in
theorem report_wr (v : h.Valid U) (u : RankOne M U E)
    (f : ∀ i, Mor (X i ⊗ₒ E i) (Y i ⊗ₒ E i))
    (z : Reads c A (fun j => h.pull (r j) (F j)))
    (base : c.Light (fun _ => ⊤) (h.check f (h.wr D E)))
    (t : ∀ j, c.Light (fun i => B i ⊓ D i) (h.pull (r j) (G j)))
    (w : ∀ j, c.Light (h.check f (h.wr (G j) E)) (h.wr (F j) E)) :
    c.Light (h.check f (h.wr B E)) (h.wr A E) := by
  refine report (r := r) f ?_ base ?_ w
  · simp only [pull_wr]
    exact z.wr v u
  · intro j
    rw [pull_wr]
    have : h.wr (fun i => B i ⊓ D i) E = fun i => h.wr B E i ⊓ h.wr D E i :=
      funext fun _ => Palet.wr_inf ..
    rw [← this]
    exact light_wr v u (t j)

end Report

end Holders

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
