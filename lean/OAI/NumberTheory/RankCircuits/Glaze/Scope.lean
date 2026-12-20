module
-- OAI.NumberTheory.EllipticRank changes: grid definitions moved. radix chosen dyadic.
public import OAI.NumberTheory.RankCircuits.Glaze.Trim
public import OAI.NumberTheory.RankCircuits.Rectangle.Port
public import OAI.NumberTheory.EllipticRank.Dense.GridOps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX Glaze
set_option synthInstance.maxSize 4096
variable (z : Station)

structure Scope where
  w : ℝˢ
  bounds : z.Width w ∧ 0 < w ∧ z.G.Mod w⁻¹
attribute [trop_trigger Scope.w] Scope.bounds

end OAI.NumberTheory.RankCircuits.Square.Station

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Glaze
set_option synthInstance.maxSize 4096

lemma Params.Scoped.mono {z : Params} {A : z.realGrid} {u v : ℝˢ} (h : z.Scoped u A) (e : u ≤ v) : z.Scoped v A := by
  standardize with h e; exact h.mono e

namespace Station.Scope
variable {z : Station} {A B : z.realGrid} {u v : ℝˢ}
variable (p : z.Scope)

theorem width : z.Width p.w := p.bounds.1

@[trop_unfold] abbrev pay : ℝˢ := z.n * p.w

/-- Within the absolute action window. -/
def Focused (A : z.realGrid) := z.Scoped (p.pay / 2) A

@[legal] theorem focused_legal : Legal p.Focused := by unfold Focused; legal

/-- Log fee negligible. -/
def Tender (o : Obs z.G) (A : z.realGrid) :=
  ∃ u : ℝˢ, 0 ≤ u ∧ u ≺ₐ[o.q.v] p.pay ∧ z.Scoped u A

variable {p} {o : Obs z.G}

namespace Tender

lemma focused (h : p.Tender o A) : p.Focused A := by
  obtain ⟨u,_,_,a⟩ := h; exact a.mono (by trop)

lemma zero : p.Tender o 0 :=
  ⟨0,le_rfl,by trop,by standardize; exact Guard.zero⟩

open Classical in
lemma one : p.Tender o 1 :=
  ⟨0,le_rfl,by trop,by have f := z.finite; standardize with f; exact Guard.one⟩

lemma coarsen (h : p.Tender ⊤ A) : p.Tender o A := by
  obtain ⟨u,e,g,a⟩ := h
  rw [Obs.top_q] at g
  exact ⟨u,e,by trop,a⟩

lemma neg (h : p.Tender o A) : p.Tender o (-A) := by
  obtain ⟨u,e,g,a⟩ := h
  exact ⟨u,e,g,by standardize with a; exact a.neg⟩

lemma add (h : p.Tender o A) (g : p.Tender o B) : p.Tender o (A+B) := by
  obtain ⟨u,_,_,a⟩ := h; obtain ⟨v,_,_,b⟩ := g
  exact ⟨max u v + 1,by trop,by trop,by have f := z.finite; standardize with f a b; exact a.add b⟩

lemma sub (h : p.Tender o A) (g : p.Tender o B) : p.Tender o (A-B) := by
  rw [show A-B = A + -B by standardize; exact sub_eq_add_neg ..]
  exact h.add g.neg

lemma mul (h : p.Tender o A) (g : p.Tender o B) : p.Tender o (A*B) := by
  obtain ⟨u,_,_,a⟩ := h; obtain ⟨v,_,_,b⟩ := g
  exact ⟨u + v,by trop,by trop,by
    have f := z.finite
    standardize with f a b
    let := @Fintype.ofFinite _ f
    exact a.mul b⟩

end Tender

variable (p)

/-- Obs relative to digit length. -/
@[trop_unfold] def Reads (o : Obs z.G) := p.w ≼ₐ[o.q.v] o.unit.val

lemma readsTop : p.Reads ⊤ := by unfold Reads; rw [Obs.top_q,Obs.top_unit]; rtrop

@[internal] def bits : ℕˢ := ★[w := p.pay](⌈w / Real.log 2⌉₊)

/-- Radix. -/
@[internal] def radix : ℕˢ := ★[n := p.bits](2^n)

lemma radix_pos : 0 < p.radix := by standardize; positivity

open Real in
@[trop_trigger hnatCast] lemma log_bounds :
    (1 : ℝˢ) ≤ p.radix ∧ p.pay ≤ hlog p.radix ∧ hlog p.radix ≤ p.pay + 1 := by
  have nn : 0 ≤ p.pay := by trop
  standardize with nn
  generalize ((_ : ℝ) * _) = x at nn ⊢
  have ep : 0 < log 2 := log_pos (by norm_num)
  push_cast
  rw [Real.log_pow]
  refine ⟨one_le_pow₀ (by norm_num), (div_le_iff₀ ep).mp (Nat.le_ceil _), ?_⟩
  calc
    _ ≤ (x / log 2 + 1) * log 2 :=
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg nn ep.le)).le ep.le
    _ ≤ x + 1 := by
      rw [add_mul, div_mul_cancel₀ _ ep.ne', one_mul]
      gcongr
      exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

lemma radix_fine : z.logSize p.radix =ₐ[z.sharp.v] p.w := by
  have lo := div_le_div_of_nonneg_right p.log_bounds.2.1 (show (0:ℝˢ) ≤ z.n by trop)
  have hi := div_le_div_of_nonneg_right p.log_bounds.2.2 (show (0:ℝˢ) ≤ z.n by trop)
  rw [add_div] at hi
  rw [pay,mul_div_cancel_left₀ _ (by trop)] at lo hi
  trop

lemma radix_width : z.logSize p.radix =ₐ[z.G.v] p.w := by
  have := p.radix_fine
  trop

@[internal] def snap (A : z.realGrid) : z.intGrid :=
  ★[d := p.radix](trim d A)

lemma snapcost (h : z.Scoped u A) :
    z.Scoped (hlog p.radix + u + 1) (z.gloss (p.snap A)) := by
  have r := p.log_bounds.1
  have f := z.finite; standardize with f h r
  exact h.snap r

end OAI.NumberTheory.RankCircuits.Square.Station.Scope
