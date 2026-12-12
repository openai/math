module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Parameters

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

open Filter Topology

/-- A bound on expense of a column operator between port layouts. When
`t` is the parameter λ of the archimedean price, this gives expense
at most 2a: the two budgets are each bounded by a (in bits per unit
site-length for TP, in temperature-scaled nats for norm). -/
structure Cost (t : ℝ) (m n : PortLayout) (E : Matrix n.port m.port ℂ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  tp : TP ((n.net.map wall).prod (m.net.map wall)) (ThermalPrice.vec E) a
  op : ThermalPrice.Op E (Real.exp (a / t))

variable {ι : Type}

/-- Presentation representative. -/
structure Rep (W : Env ι) (d : Bulk ι) (X : Frame ι) where
  pp : ∀ i, PP (X i)
  size : W.Mild (fun i => (pp i).size / d i)
  rad : W.Mild (fun i => (pp i).portLayout.rad / W.eps i)

namespace Rep

variable {W : Env ι} {d e : Bulk ι} {X Y Z : Frame ι}

@[ext] lemma ext {p q : Rep W d X} (h : ∀ i, p.pp i = q.pp i) : p = q := by
  cases p
  cases q
  cases funext h
  rfl

/-- Literal arrow: can map solutions by inexpensive column operators
for almost all parameters. -/
def Lit (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) : Prop :=
  ∃ a : ι → ℝ, W.Mild (fun i => a i / W.eps i) ∧ ∀ᶠ i in W.U, ∃ E,
    Cost (W.t i) (p.pp i).portLayout (q.pp i).portLayout E (a i) ∧
    (p.pp i).Action (q.pp i) (M i) E

lemma dim (p : Rep W d X) : W.Mild (fun i => X.dim i / d i) :=
  p.size.of_le fun i =>
    div_le_div_of_nonneg_right (p.pp i).dim_le_size (d.pos i).le

/-- Enlarge dimension scale. -/
@[implicit_reducible]
def rescale (p : Rep W d X) (h : W.Fits d e) : Rep W e X :=
  ⟨p.pp, p.size.rescale h, p.rad⟩

lemma Lit.rescale {p : Rep W d X} {q : Rep W d Y} {M : Mats Y X}
    (h : p.Lit q M) (s : W.Fits d e) :
    (p.rescale s).Lit (q.rescale s) M := h

/-- From a family of generators. -/
@[implicit_reducible]
def ofGen (X : Frame ι) (g : ∀ i, Gen (X i)) (hs : W.Mild (fun i => X.dim i / d i))
    (hr : W.Mild (fun i => (g i).portLayout.rad / W.eps i)) : Rep W d X where
  pp i := (g i).pp
  size := by simpa only [PP.size_pp, Frame.dim] using hs
  rad := hr

/-- Single-leg wire, varying position. -/
@[implicit_reducible]
def wire (W : Env ι) (X : Reg ι) (y : ι → ℝ)
    (h : W.Mild (fun i => |y i| / W.eps i)) : Rep W X.bulk X :=
  ofGen X (fun i => Gen.wire (y i) (X i))
    (by simpa [div_self (X.dim_pos _).ne'] using W.mild_const 1)
    (h.of_le fun i =>
      div_le_div_of_nonneg_right (PortLayout.rad_atom_le ..) (W.eps_pos i).le)

@[implicit_reducible]
def origin (W : Env ι) (X : Reg ι) : Rep W X.bulk X :=
  wire W X (fun _ => 0) (by simpa using W.mild_const 0)

@[implicit_reducible]
def reindex (p : Rep W d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) : Rep W d Y where
  pp i := (p.pp i).reindex (s i)
  size := by simpa using p.size
  rad := p.rad

@[implicit_reducible]
def push (p : Rep W d X) (Y : Frame ι) (M : Mats Y X) (h : ∀ i, Surj (M i)) :
    Rep W d Y where
  pp i := (p.pp i).push (M i) (h i)
  size := p.size.of_le fun i =>
    div_le_div_of_nonneg_right (PP.size_push_le ..) (d.pos i).le
  rad := p.rad

@[implicit_reducible]
def pull (q : Rep W d Y) (X : Frame ι) (M : Mats Y X) (h : ∀ i, Inj (M i)) :
    Rep W d X where
  pp i := (q.pp i).pull (M i) (h i)
  size := by simpa using q.size
  rad := q.rad

@[implicit_reducible]
def sum (p : Rep W d X) (q : Rep W d Y) : Rep W d (X.sum Y) where
  pp i := (p.pp i).sum (q.pp i)
  size := by simpa [add_div] using p.size.add q.size
  rad := (p.rad.max q.rad).of_le fun i => by
    rw [max_div_div_right (W.eps_pos i).le]
    exact div_le_div_of_nonneg_right (PP.rad_sum_le ..) (W.eps_pos i).le

@[implicit_reducible]
def merge (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) : Rep W d Y :=
  (p.sum q).push Y _ (fun i => Surj.codiag (M i))

@[implicit_reducible]
def guardAlong (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) : Rep W d X :=
  (p.sum q).pull X _ (fun i => Inj.graph (M i))

@[implicit_reducible]
def prod (p : Rep W d X) (q : Rep W e Y) : Rep W (d * e) (X.prod Y) where
  pp i := (p.pp i).prod (q.pp i)
  size := by
    simpa [div_mul_div_comm] using p.size.mul q.size
      (fun i => div_nonneg (q.pp i).size_nonneg (e.pos i).le)
  rad := (p.rad.max q.rad).of_le fun i => by
    rw [max_div_div_right (W.eps_pos i).le]
    exact div_le_div_of_nonneg_right (PortLayout.rad_prod_le ..) (W.eps_pos i).le

end Rep

/-- Scalar matrix for a shift. -/
def dilation (t s : ℝ) (X : Type) [DecidableEq X] : Matrix X X ℂ :=
  (Real.exp (s / t) : ℂ) • (1 : Matrix X X ℂ)

@[simp] theorem dilation_mulVec (t s : ℝ) {X : Type} [DecidableEq X] [Fintype X]
    (v : X → ℂ) : dilation t s X *ᵥ v = (Real.exp (s / t) : ℂ) • v := by
  rw [dilation, smul_mulVec, one_mulVec]

lemma Surj.dilation (t s : ℝ) (X : Type) [DecidableEq X] [Fintype X] :
    Surj (dilation t s X) := fun v =>
  ⟨(Real.exp (s / t) : ℂ)⁻¹ • v, by
    rw [dilation_mulVec]
    exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) v⟩

@[implicit_reducible]
def PP.shift {X : Type} [DecidableEq X] [Fintype X] (p : PP X) (t s : ℝ) : PP X :=
  p.push _ (Surj.dilation t s X)

namespace Rep

variable {W : Env ι} {d : Bulk ι} {X Y : Frame ι}

@[implicit_reducible]
def shift (p : Rep W d X) (s : ℝ) : Rep W d X :=
  p.push X _ (fun i => Surj.dilation (W.t i) s (X i))

/-! Unfolding API for pp projection. -/

variable (p : Rep W d X) (q : Rep W d Y) (i : ι)

@[simp] theorem sum_pp : (p.sum q).pp i = (p.pp i).sum (q.pp i) := rfl
@[simp] theorem merge_pp (M : Mats Y X) :
    (p.merge q M).pp i = (p.pp i).merge (q.pp i) (M i) := rfl
@[simp] theorem guardAlong_pp (M : Mats Y X) :
    (p.guardAlong q M).pp i = (p.pp i).guardAlong (q.pp i) (M i) := rfl
@[simp] theorem shift_pp (s : ℝ) : (p.shift s).pp i = (p.pp i).shift (W.t i) s := rfl

@[simp] theorem reindex_pp (s : ∀ i, X i ≃ Y i) :
    (p.reindex Y s).pp i = (p.pp i).reindex (s i) := rfl
@[simp] theorem push_pp (M : Mats Y X) (h : ∀ i, Surj (M i)) :
    (p.push Y M h).pp i = (p.pp i).push (M i) (h i) := rfl
@[simp] theorem pull_pp (M : Mats Y X) (h : ∀ i, Inj (M i)) :
    (q.pull X M h).pp i = (q.pp i).pull (M i) (h i) := rfl
@[simp] theorem prod_pp {e} (r : Rep W e Y) :
    (p.prod r).pp i = (p.pp i).prod (r.pp i) := rfl
@[simp] theorem rescale_pp {e} (h : W.Fits d e) : (p.rescale h).pp i = p.pp i := rfl

@[simp] theorem ofGen_pp (g : ∀ i, Gen (X i)) hs hr :
    (ofGen (W := W) (d := d) X g hs hr).pp i = (g i).pp := rfl

@[simp] theorem wire_pp (R : Reg ι) (y : ι → ℝ) h :
    (wire W R y h).pp i = PP.wire (y i) (R i) := rfl

@[simp] theorem origin_pp (R : Reg ι) :
    (origin W R).pp i = PP.wire 0 (R i) := rfl
