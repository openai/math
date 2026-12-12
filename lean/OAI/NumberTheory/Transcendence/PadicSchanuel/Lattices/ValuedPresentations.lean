module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ArrowLaws
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ValuationSection

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Valued presentations and their maps

Families of presentations indexed by an ultrafilter have controlled row
count relative to the dimension scale and controlled site radius relative
to the growth scale. Literal arrows are witnessed by column operators
with bounded coefficient tensor cost and logarithmic operator norm.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Parameters`,
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Representative`,
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.ArrowLaws`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Filter Topology

/-- A family of temperatures λ (here `t`), nonarchimedean prices, and hub
directions, as the large parameter goes to infinity along an ultrafilter.
We distinguish `eps` (typically the inverse square root of the replication
parameter) from the temperature, which may be even smaller. -/
structure ValuedEnvironment (ι : Type) extends Pace ι where
  t : ι → ℝ
  price : ∀ i, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ (t i)
  side : ι → Side
  t_le (i) : t i ≤ eps i

variable {ι : Type}

namespace ValuedEnvironment

variable (W : ValuedEnvironment ι)

lemma t_pos (i) : 0 < W.t i := (W.price i).tpos

lemma t_zero : Tendsto W.t W.U (𝓝 0) :=
  squeeze_zero (fun i => (W.t_pos i).le) W.t_le W.eps_zero

/-- Reflect the hub direction. -/
@[implicit_reducible]
def opp : ValuedEnvironment ι := { W with side i := (W.side i).flip }

@[simp] lemma opp_opp : W.opp.opp = W := by simp [opp]

end ValuedEnvironment
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

open Filter Topology

/-- A bound on expense of a column operator between modems. When
`t` is the parameter λ of the nonarchimedean price, this gives expense
at most 2a: the two budgets are each bounded by a (in bits per unit
site-length for TP, in temperature-scaled nats for norm). -/
structure ValuedColumnCost (t : ℝ) (m n : PortLayout) (E : Matrix n.port m.port ℂ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  tp : TP ((n.net.map wall).prod (m.net.map wall)) (ThermalPrice.vec E) a
  op : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound E (Real.exp (a / t))

variable {ι : Type}

/-- Presentation representative. -/
structure ValuedPresentation (W : ValuedEnvironment ι) (d : Bulk ι) (X : Frame ι) where
  pp : ∀ i, PP (X i)
  size : W.Mild (fun i => (pp i).size / d i)
  rad : W.Mild (fun i => (pp i).portLayout.rad / W.eps i)

namespace ValuedPresentation

variable {W : ValuedEnvironment ι} {d e : Bulk ι} {X Y Z : Frame ι}

@[ext] lemma ext {p q : ValuedPresentation W d X} (h : ∀ i, p.pp i = q.pp i) : p = q := by
  cases p
  cases q
  cases funext h
  rfl

/-- Literal arrow: can map solutions by inexpensive column operators
for almost all parameters. -/
def Lit (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) : Prop :=
  ∃ a : ι → ℝ, W.Mild (fun i => a i / W.eps i) ∧ ∀ᶠ i in W.U, ∃ E,
    ValuedColumnCost (W.t i) (p.pp i).portLayout (q.pp i).portLayout E (a i) ∧
    (p.pp i).Action (q.pp i) (M i) E

lemma dim (p : ValuedPresentation W d X) : W.Mild (fun i => X.dim i / d i) :=
  p.size.of_le fun i =>
    div_le_div_of_nonneg_right (p.pp i).dim_le_size (d.pos i).le

/-- Enlarge dimension scale. -/
@[implicit_reducible]
def rescale (p : ValuedPresentation W d X) (h : W.Fits d e) : ValuedPresentation W e X :=
  ⟨p.pp, p.size.rescale h, p.rad⟩

lemma Lit.rescale {p : ValuedPresentation W d X} {q : ValuedPresentation W d Y} {M : Mats Y X}
    (h : p.Lit q M) (s : W.Fits d e) :
    (p.rescale s).Lit (q.rescale s) M := h

/-- From a family of generators. -/
@[implicit_reducible]
def ofGen (X : Frame ι) (g : ∀ i, Gen (X i)) (hs : W.Mild (fun i => X.dim i / d i))
    (hr : W.Mild (fun i => (g i).portLayout.rad / W.eps i)) : ValuedPresentation W d X where
  pp i := (g i).pp
  size := by simpa only [PP.size_pp, Frame.dim] using hs
  rad := hr

/-- Single-leg wire, varying position. -/
@[implicit_reducible]
def wire (W : ValuedEnvironment ι) (X : Reg ι) (y : ι → ℝ)
    (h : W.Mild (fun i => |y i| / W.eps i)) : ValuedPresentation W X.bulk X :=
  ofGen X (fun i => Gen.wire (y i) (X i))
    (by simpa [div_self (X.dim_pos _).ne'] using W.mild_const 1)
    (h.of_le fun i =>
      div_le_div_of_nonneg_right (PortLayout.rad_atom_le ..) (W.eps_pos i).le)

@[implicit_reducible]
def origin (W : ValuedEnvironment ι) (X : Reg ι) : ValuedPresentation W X.bulk X :=
  wire W X (fun _ => 0) (by simpa using W.mild_const 0)

@[implicit_reducible]
def reindex (p : ValuedPresentation W d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) : ValuedPresentation W d Y where
  pp i := (p.pp i).reindex (s i)
  size := by simpa using p.size
  rad := p.rad

@[implicit_reducible]
def push (p : ValuedPresentation W d X) (Y : Frame ι) (M : Mats Y X) (h : ∀ i, Surj (M i)) :
    ValuedPresentation W d Y where
  pp i := (p.pp i).push (M i) (h i)
  size := p.size.of_le fun i =>
    div_le_div_of_nonneg_right (PP.size_push_le ..) (d.pos i).le
  rad := p.rad

@[implicit_reducible]
def pull (q : ValuedPresentation W d Y) (X : Frame ι) (M : Mats Y X) (h : ∀ i, Inj (M i)) :
    ValuedPresentation W d X where
  pp i := (q.pp i).pull (M i) (h i)
  size := by simpa using q.size
  rad := q.rad

@[implicit_reducible]
def sum (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) : ValuedPresentation W d (X.sum Y) where
  pp i := (p.pp i).sum (q.pp i)
  size := by simpa [add_div] using p.size.add q.size
  rad := (p.rad.max q.rad).of_le fun i => by
    rw [max_div_div_right (W.eps_pos i).le]
    exact div_le_div_of_nonneg_right (PP.rad_sum_le ..) (W.eps_pos i).le

@[implicit_reducible]
def merge (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) : ValuedPresentation W d Y :=
  (p.sum q).push Y _ (fun i => Surj.codiag (M i))

@[implicit_reducible]
def guardAlong (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) : ValuedPresentation W d X :=
  (p.sum q).pull X _ (fun i => Inj.graph (M i))

@[implicit_reducible]
def prod (p : ValuedPresentation W d X) (q : ValuedPresentation W e Y) : ValuedPresentation W (d * e) (X.prod Y) where
  pp i := (p.pp i).prod (q.pp i)
  size := by
    simpa [div_mul_div_comm] using p.size.mul q.size
      (fun i => div_nonneg (q.pp i).size_nonneg (e.pos i).le)
  rad := (p.rad.max q.rad).of_le fun i => by
    rw [max_div_div_right (W.eps_pos i).le]
    exact div_le_div_of_nonneg_right (PortLayout.rad_prod_le ..) (W.eps_pos i).le

end ValuedPresentation

/-- Scalar matrix for a shift. -/
def dilationₚ (t s : ℝ) (X : Type) [DecidableEq X] : Matrix X X ℂ :=
  (HasFullValueGroup.exp (s / t) : ℂ) • (1 : Matrix X X ℂ)

@[simp] theorem dilation_mulVecₚ (t s : ℝ) {X : Type} [DecidableEq X] [Fintype X]
    (v : X → ℂ) : dilationₚ t s X *ᵥ v = (HasFullValueGroup.exp (s / t) : ℂ) • v := by
  rw [dilationₚ, smul_mulVec, one_mulVec]

lemma Surj.dilationₚ (t s : ℝ) (X : Type) [DecidableEq X] [Fintype X] :
    Surj (dilationₚ t s X) := fun v =>
  ⟨(HasFullValueGroup.exp (s / t) : ℂ)⁻¹ • v, by
    rw [dilation_mulVecₚ]
    exact smul_inv_smul₀ (HasFullValueGroup.exp_ne_zero _) v⟩

@[implicit_reducible]
def PP.shiftₚ {X : Type} [DecidableEq X] [Fintype X] (p : PP X) (t s : ℝ) : PP X :=
  p.push _ (Surj.dilationₚ t s X)

namespace ValuedPresentation

variable {W : ValuedEnvironment ι} {d : Bulk ι} {X Y : Frame ι}

@[implicit_reducible]
def shift (p : ValuedPresentation W d X) (s : ℝ) : ValuedPresentation W d X :=
  p.push X _ (fun i => Surj.dilationₚ (W.t i) s (X i))

/-! Unfolding API for pp projection. -/

variable (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (i : ι)

@[simp] theorem sum_pp : (p.sum q).pp i = (p.pp i).sum (q.pp i) := rfl
@[simp] theorem merge_pp (M : Mats Y X) :
    (p.merge q M).pp i = (p.pp i).merge (q.pp i) (M i) := rfl
@[simp] theorem guardAlong_pp (M : Mats Y X) :
    (p.guardAlong q M).pp i = (p.pp i).guardAlong (q.pp i) (M i) := rfl
@[simp] theorem shift_pp (s : ℝ) : (p.shift s).pp i = (p.pp i).shiftₚ (W.t i) s := rfl

@[simp] theorem reindex_pp (s : ∀ i, X i ≃ Y i) :
    (p.reindex Y s).pp i = (p.pp i).reindex (s i) := rfl
@[simp] theorem push_pp (M : Mats Y X) (h : ∀ i, Surj (M i)) :
    (p.push Y M h).pp i = (p.pp i).push (M i) (h i) := rfl
@[simp] theorem pull_pp (M : Mats Y X) (h : ∀ i, Inj (M i)) :
    (q.pull X M h).pp i = (q.pp i).pull (M i) (h i) := rfl
@[simp] theorem prod_pp {e} (r : ValuedPresentation W e Y) :
    (p.prod r).pp i = (p.pp i).prod (r.pp i) := rfl
@[simp] theorem rescale_pp {e} (h : W.Fits d e) : (p.rescale h).pp i = p.pp i := rfl

@[simp] theorem ofGen_pp (g : ∀ i, Gen (X i)) hs hr :
    (ofGen (W := W) (d := d) X g hs hr).pp i = (g i).pp := rfl

@[simp] theorem wire_pp (R : Reg ι) (y : ι → ℝ) h :
    (wire W R y h).pp i = PP.wire (y i) (R i) := rfl

@[simp] theorem origin_pp (R : Reg ι) :
    (origin W R).pp i = PP.wire 0 (R i) := rfl

end ValuedPresentation
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

/-!
# Elementary literal-arrow calculus for cloud representatives

`ValuedArrowLaws` is an assembly interface containing composition and the
elementary universal properties. No volume is involved.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

variable {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι} {X Y Z : Frame ι}

/-- Elementary laws at one scale. -/
structure ValuedArrowLawsAt (W : ValuedEnvironment ι) (d : Bulk ι) : Prop where
  zero {X Y : Frame ι} (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) : p.Lit q 0
  scalar {X : Frame ι} (p : ValuedPresentation W d X) (c : ι → ℂ) (hc : ∀ i, ν (c i) ≤ 1) :
    p.Lit p (fun i => c i • (1 : Matrix (X i) (X i) ℂ))
  comp {X Y Z : Frame ι} {p : ValuedPresentation W d X} {q : ValuedPresentation W d Y} {r : ValuedPresentation W d Z}
    {N : Mats Z Y} {M : Mats Y X} :
    q.Lit r N → p.Lit q M → p.Lit r (fun i => N i * M i)
  rows {X Y Z : Frame ι} {p : ValuedPresentation W d X} {q : ValuedPresentation W d Y} {r : ValuedPresentation W d Z}
    {M : Mats Y X} {N : Mats Z X} :
    p.Lit (q.sum r) (fun i => fromRows (M i) (N i)) ↔ p.Lit q M ∧ p.Lit r N
  cols {X Y Z : Frame ι} {p : ValuedPresentation W d X} {q : ValuedPresentation W d Y} {r : ValuedPresentation W d Z}
    {M : Mats Z X} {N : Mats Z Y} :
    (p.sum q).Lit r (fun i => fromCols (M i) (N i)) ↔ p.Lit r M ∧ q.Lit r N

class ValuedArrowLaws : Prop where
  identity {t : ℝ} (m : PortLayout) [DecidableEq m.port] :
    ValuedColumnCost t m m 1 0
  laws {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι} : ValuedArrowLawsAt W d

namespace ValuedPresentation

open Filter

variable {p : ValuedPresentation W d X} {q : ValuedPresentation W d Y} {r : ValuedPresentation W d Z}
  {M : Mats Y X} {N : Mats Z Y}

lemma Lit.congr {M' : Mats Y X} (h : p.Lit q M)
    (e : ∀ᶠ i in W.U, M i = M' i) : p.Lit q M' := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,(h.and e).mono fun i hi => by rw [← hi.2]; exact hi.1⟩

lemma lit_of_cost_zero
    (h : ∀ i, ∃ E, ValuedColumnCost (W.t i) (p.pp i).portLayout (q.pp i).portLayout E 0 ∧
        (p.pp i).Action (q.pp i) (M i) E) :
    p.Lit q M :=
  ⟨fun _ => 0, by simpa using W.mild_const 0, .of_forall h⟩

lemma push_lit {hm : ∀ i, Surj (M i)} :
    (p.push Y M hm).Lit r N ↔ p.Lit r (fun i => N i * M i) := by
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨a,ha,h.mono ?_⟩
    rintro i ⟨E,hE,h⟩
    refine ⟨E,hE,fun v x hx => ?_⟩
    rw [← mulVec_mulVec]
    exact h ((PP.sol_push _ _ (hm i) ..).mpr ⟨_,hx,rfl⟩)
  · rintro ⟨a,ha,h⟩
    refine ⟨a,ha,h.mono ?_⟩
    rintro i ⟨E,hE,h⟩
    refine ⟨E,hE,fun v y hy => ?_⟩
    obtain ⟨x,hx,rfl⟩ := (PP.sol_push (p.pp i) _ (hm i) ..).mp hy
    rw [mulVec_mulVec]
    exact h hx

lemma lit_pull {hn : ∀ i, Inj (N i)} :
    p.Lit (r.pull Y N hn) M ↔ p.Lit r (fun i => N i * M i) := by
  simp only [Lit, pull_pp, PP.Action, PP.sol_pull, mulVec_mulVec]
  rfl

variable [ValuedArrowLaws]

lemma lit_zero (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) : p.Lit q 0 :=
  ValuedArrowLaws.laws.zero p q

lemma Lit.comp (h : q.Lit r N) (k : p.Lit q M) :
    p.Lit r (fun i => N i * M i) := ValuedArrowLaws.laws.comp h k

lemma lit_one (p : ValuedPresentation W d X) : p.Lit p 1 := by
  simpa using! ValuedArrowLaws.laws.scalar p (fun _ => 1) (by simp)

lemma lit_rows {T : Mats Z X} :
    p.Lit (q.sum r) (fun i => fromRows (M i) (T i)) ↔ p.Lit q M ∧ p.Lit r T :=
  ValuedArrowLaws.laws.rows

lemma lit_cols {T : Mats Z X} :
    (p.sum q).Lit r (fun i => fromCols (T i) (N i)) ↔ p.Lit r T ∧ q.Lit r N :=
  ValuedArrowLaws.laws.cols

lemma Lit.add {T : Mats Y X} (h : p.Lit q M) (k : p.Lit q T) :
    p.Lit q (M + T) := by
  simpa [fromCols_mul_fromRows] using!
    (lit_cols.mpr ⟨h,k⟩).comp (lit_rows.mpr ⟨lit_one p,lit_one p⟩)

lemma Lit.neg (h : p.Lit q M) : p.Lit q (-M) := by
  simpa using! h.comp (ValuedArrowLaws.laws.scalar p (fun _ => -1) (by simp))

lemma lit_push (p : ValuedPresentation W d X) (Y : Frame ι) (M : Mats Y X)
    (hm : ∀ i, Surj (M i)) : p.Lit (p.push Y M hm) M := by
  simpa using push_lit.mp (lit_one (p.push Y M hm))

lemma pull_lit (q : ValuedPresentation W d Y) (X : Frame ι) (M : Mats Y X)
    (hm : ∀ i, Inj (M i)) : (q.pull X M hm).Lit q M := by
  simpa using lit_pull.mp (lit_one (q.pull X M hm))

lemma merge_lit :
    (p.merge q M).Lit r N ↔ p.Lit r (fun i => N i * M i) ∧ q.Lit r N := by
  simp only [merge, push_lit, mul_fromCols, Matrix.mul_one, lit_cols]

lemma lit_guardAlong :
    p.Lit (q.guardAlong r N) M ↔ p.Lit q M ∧ p.Lit r (fun i => N i * M i) := by
  simp only [guardAlong, lit_pull, fromRows_mul, Matrix.one_mul, lit_rows]

lemma lit_merge_left (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) :
    p.Lit (p.merge q M) M := by
  simpa using (merge_lit.mp (lit_one (p.merge q M))).1

lemma lit_merge_right (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) :
    q.Lit (p.merge q M) 1 := (merge_lit.mp (lit_one (p.merge q M))).2

lemma guardAlong_lit_left (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) :
    (p.guardAlong q M).Lit p 1 :=
  (lit_guardAlong.mp (lit_one (p.guardAlong q M))).1

lemma guardAlong_lit_right (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) :
    (p.guardAlong q M).Lit q M := by
  simpa using (lit_guardAlong.mp (lit_one (p.guardAlong q M))).2

lemma Lit.pre {p' : ValuedPresentation W d X} (h : p.Lit q M) (k : p'.Lit p 1) :
    p'.Lit q M := by simpa using h.comp k

lemma Lit.post {q' : ValuedPresentation W d Y} (h : p.Lit q M) (k : q.Lit q' 1) :
    p.Lit q' M := by simpa using k.comp h

end ValuedPresentation

section

variable {A B : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
@[simp] lemma dilation_zeroₚ (t : ℝ) :
    dilationₚ t 0 A = 1 := by simp [dilationₚ]

lemma dilation_mulₚ [Fintype B] [DecidableEq B] (t s : ℝ) (M : Matrix B A ℂ) :
    dilationₚ t s B * M = M * dilationₚ t s A := by
  simp [dilationₚ]

lemma dilation_compₚ (t s u : ℝ) :
    dilationₚ t u A * dilationₚ t s A = dilationₚ t (s + u) A := by
  simp [dilationₚ, add_div, HasFullValueGroup.exp_add, smul_smul]

end

lemma ValuedPresentation.lit_shift [ValuedArrowLaws] (p : ValuedPresentation W d X) {s t : ℝ} (h : s ≤ t) :
    (p.shift s).Lit (p.shift t) 1 := by
  rw [ValuedPresentation.shift, ValuedPresentation.push_lit]
  have hs : p.Lit p (fun i => dilationₚ (W.t i) (s - t) (X i)) := by
    apply ValuedArrowLaws.laws.scalar
    intro i
    rw [HasFullValueGroup.ν_exp, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (W.t_pos i).le
  simpa [ValuedPresentation.shift, dilation_compₚ] using
    (p.lit_push X _ (fun i => Surj.dilationₚ (W.t i) t _)).comp hs

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
