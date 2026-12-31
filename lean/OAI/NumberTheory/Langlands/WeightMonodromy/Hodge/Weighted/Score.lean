module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Receipt
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Pad.ChargeRate
public import OAI.ArithmeticGeometry.Langlands.Codec.Digits

/-!
# Decoding by p-adic congruence

D can vary from band to band and need not complete to K. We use
a partial decoder, reading exactly those elements congruent to
elements of the integers of K.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open ArithmeticGeometry.Langlands

open _root_.NumberField

variable {p : ℕ} [Fact p.Prime] {D : Type} [Field D] {b : ℕ}

namespace Core

variable (c : Core p)

lemma resChar_eq : (resChar c.K).val = p :=
  PEmbedding.resChar_eq ⟨c.j,c.iso⟩

lemma norm_j (x : c.K) : ‖c.j x‖ = ‖x‖ :=
  c.iso.norm_map_of_map_zero (map_zero _) _

/-- Congruence with a scalar. -/
def Near (b : ℕ) (x : QpBar p) (u : integers c.K) : Prop :=
  ‖x - c.j u‖ ≤ ((p : ℝ)^b)⁻¹

lemma near_of_eq {x} {u : integers c.K} (h : x = c.j u) :
    c.Near b x u := by
  unfold Near
  rw [h, sub_self, norm_zero]
  exact inv_nonneg.mpr (by positivity)

variable {c} {x y : QpBar p} {u v : integers c.K}

lemma Near.sub (h : c.Near b x u) (h' : c.Near b y v) :
    c.Near b (x-y) (u-v) := by
  change ‖x-y - c.j ((u:c.K)-v)‖ ≤ _
  rw [map_sub, sub_sub_sub_comm]
  rw [sub_eq_add_neg _ (y - _)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h (by rw [norm_neg]; exact h'))

lemma Near.single (h : c.Near b x u) (h' : c.Near b x v) :
    Word.mk b u = Word.mk b v := by
  rw [Word.mk_eq,c.resChar_eq]
  have hz := h.sub h'
  rw [Near, sub_self, zero_sub, norm_neg, c.norm_j] at hz
  exact hz

lemma Near.norm (h : c.Near b x u) : ‖x‖ ≤ 1 := by
  rw [← sub_add_cancel x (c.j u)]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [c.norm_j]
  exact max_le (le_trans h (inv_le_one_of_one_le₀ (one_le_pow₀ p1))) u.property

lemma Near.mul (h : c.Near b x u) (h' : c.Near b y v) :
    c.Near b (x*y) (u*v) := by
  change ‖x*y - c.j ((u:c.K)*v)‖ ≤ _
  rw [map_mul, show x*y - c.j u * c.j v = x*(y-c.j v)+(x-c.j u)*c.j v by ring]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_mul,norm_mul,c.norm_j]
  exact max_le ((mul_le_of_le_one_left (norm_nonneg _) h.norm).trans h')
    ((mul_le_of_le_one_right (norm_nonneg _) v.property).trans h)

variable (c)

/-- Decoder on a field embedded in the same p-adic algebraic closure. -/
def decoder (σ : D →+* QpBar p) (b : ℕ) : Decoder D (Word c.K b) where
  reads a w := ∃ u, c.Near b (σ a) u ∧ Word.mk b u = w
  zero := ⟨0, c.near_of_eq (by simp), map_zero _⟩
  sub := by
    rintro _ _ _ _ ⟨u,h,rfl⟩ ⟨v,g,rfl⟩
    exact ⟨u-v,by rw [map_sub]; exact h.sub g,map_sub ..⟩
  single := by
    rintro _ _ _ ⟨u,h,rfl⟩ ⟨v,g,rfl⟩
    exact h.single g

variable {c} {σ : D →+* QpBar p}

theorem Near.lifts {a : D} (h : c.Near b (σ a) u) :
    (c.decoder σ b).lifts (fun w => Word.mk b u * w) a := by
  rintro _ _ ⟨v,g,rfl⟩
  exact ⟨u*v,by rw [map_mul]; exact h.mul g,map_mul ..⟩

end Core

namespace Pad

open Combinatorics.Langlands

variable [NumberField D] {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {k l : ℕ} {h : k ≤ b} {g : l ≤ b}
  {pd : Pad D (Word K b)}

def Print.slip (q : pd.Print (Word.reduce h).toAddMonoidHom) : Slip K b k where
  le := h
  put := q.put
  put_zero := q.put_zero
  back := q.trim_put

lemma Print.cost_slip (x : pd.Print (Word.reduce h).toAddMonoidHom)
    (y : pd.Print (Word.reduce g).toAddMonoidHom) (u : integers K) :
    x.slip.cost y.slip u = logSize (carries x y (fun w => Word.mk b u * w)) := rfl

end Pad
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
