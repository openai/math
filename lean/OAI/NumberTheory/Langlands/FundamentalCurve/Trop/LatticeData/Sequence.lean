module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Alpha
public import OAI.NumberTheory.Langlands.FundamentalCurve.MeterBasic
public import Mathlib.Order.Sublattice
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Local
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits.Interpolation

/-!
# Sequence lattices

We apply the lattice functional to moderate sequences of lattice elements,
degree given by ultralimit. On a system X this `alpha` still gives the least
gain (here over all moderate sequences); in particular if we can exhibit
a common moderate sequence where two systems attain their prices pointwise,
we can estimate the price of their absolute difference.

Weights here **multiply** degrees (so use the reciprocal of any normalizing
weight). They need only be nonnegative.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData

open Filter Topology

public structure Sequence (k R : Type) (L : ℕ → Type*)
    [Field k] [CommRing R] [Algebra k R] [∀ n, Lattice (L n)] where
  lat : ∀ n, LatticeData k R (L n)
  base : ∀ n, L n
  scale : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ scale n
  bound (u : Rˣ) : ∃ c : ℝ, ∀ n,
    scale n * (lat n).δ (base n) ((lat n).perm u (base n)) ≤ c

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

section

variable {L : Type*} [Lattice L] (w : LatticeData k R L)

lemma δ_nonneg (A B : L) : 0 ≤ w.δ A B := sub_nonneg.mpr (w.mono le_sup_left)

public lemma perm_inv (u : Rˣ) (A : L) : w.perm u⁻¹ (w.perm u A) = A := by
  rw [← perm_mul, inv_mul_cancel, perm_one]

end


namespace Sequence

variable {L : ℕ → Type*} [∀ n, Lattice (L n)] (s : Sequence k R L)

@[expose] public def Bdd (A B : ∀ n, L n) :=
  ∃ c : ℝ, ∀ n, s.scale n * (s.lat n).δ (A n) (B n) ≤ c

@[expose] public def Moderate (A : ∀ n, L n) :=
  s.Bdd s.base A ∧ s.Bdd A s.base

lemma bdd_self (A : ∀ n, L n) : s.Bdd A A := ⟨0, by simp [δ]⟩

variable {s} {A B C D : ∀ n, L n}

lemma Bdd.trans (h : s.Bdd A B) (i : s.Bdd B C) : s.Bdd A C := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := i
  refine ⟨a+b, fun n => (mul_le_mul_of_nonneg_left ((s.lat n).triangle _ (B n) _)
    (s.nonneg n)).trans ?_⟩
  rw [mul_add]
  exact add_le_add (ha n) (hb n)

lemma Bdd.lattice (h : s.Bdd A C) (i : s.Bdd B D) :
    s.Bdd (A ⊓ B) (C ⊓ D) ∧ s.Bdd (A ⊔ B) (C ⊔ D) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := i
  have hab (n) : s.scale n * ((s.lat n).δ (A n) (C n) + (s.lat n).δ (B n) (D n)) ≤ a + b := by
    rw [mul_add]; exact add_le_add (ha n) (hb n)

  constructor
  · refine ⟨a+b, fun n => (mul_le_mul_of_nonneg_left
      (le_trans ?_ ((s.lat n).δ_lattice ..)) (s.nonneg n)).trans (hab n)⟩
    exact le_add_of_nonneg_right (δ_nonneg ..)
  · refine ⟨a+b, fun n => (mul_le_mul_of_nonneg_left
      (le_trans ?_ ((s.lat n).δ_lattice ..)) (s.nonneg n)).trans (hab n)⟩
    exact le_add_of_nonneg_left (δ_nonneg ..)

lemma Bdd.perm (h : s.Bdd A B) (u : Rˣ) :
    s.Bdd (fun n => (s.lat n).perm u (A n)) (fun n => (s.lat n).perm u (B n)) := by
  simpa only [Bdd, δ_perm] using h

lemma Moderate.perm (h : s.Moderate A) (u : Rˣ) :
    s.Moderate (fun n => (s.lat n).perm u (A n)) := by
  refine ⟨Bdd.trans (s.bound u) (h.1.perm u), (h.2.perm u).trans ?_⟩
  obtain ⟨c,hc⟩ := s.bound u⁻¹
  refine ⟨c, fun n => ?_⟩
  rw [← δ_perm _ u⁻¹, perm_inv]
  exact hc n

variable (s)

@[expose] public def latSeq : Sublattice (∀ n, L n) where
  carrier := {A | s.Moderate A}
  supClosed' _ h _ i :=
    ⟨by simpa using (h.1.lattice i.1).2, by simpa using (h.2.lattice i.2).2⟩
  infClosed' _ h _ i :=
    ⟨by simpa using (h.1.lattice i.1).1, by simpa using (h.2.lattice i.2).1⟩


public lemma base_moderate : s.Moderate s.base := ⟨s.bdd_self _, s.bdd_self _⟩

@[expose] public def root : s.latSeq := ⟨_, s.base_moderate⟩

public instance : Nonempty s.latSeq := ⟨s.root⟩

def deg (A : s.latSeq) : ℝ :=
  Reading.ultralim fun n =>
    s.scale n * ((s.lat n).deg (A.val n) - (s.lat n).deg (s.base n))

lemma tendsto_deg (A : s.latSeq) :
    Tendsto (fun n => s.scale n * ((s.lat n).deg (A.val n) - (s.lat n).deg (s.base n)))
      (hyperfilter ℕ) (𝓝 (s.deg A)) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := A.property
  apply Reading.tendsto_ultralim (a := -b) (b := a)
  · intro n
    rw [neg_le, ← mul_neg, neg_sub]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (s.nonneg n)) (hb n)
    exact sub_le_sub_right ((s.lat n).mono le_sup_right) _
  · intro n
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (s.nonneg n)) (ha n)
    exact sub_le_sub_right ((s.lat n).mono le_sup_right) _

lemma tendsto_sub (A B : s.latSeq) :
    Tendsto (fun n => s.scale n * ((s.lat n).deg (A.val n) - (s.lat n).deg (B.val n)))
      (hyperfilter ℕ) (𝓝 (s.deg A - s.deg B)) :=
  ((s.tendsto_deg A).sub (s.tendsto_deg B)).congr fun _ => by ring


def perm (u : Rˣ) : s.latSeq ≃o s.latSeq where
  toFun A := ⟨_, Moderate.perm A.property u⟩
  invFun A := ⟨_, Moderate.perm A.property u⁻¹⟩
  left_inv _ := Subtype.ext (funext fun _ => perm_inv ..)
  right_inv A := Subtype.ext (funext fun n => by simpa using (s.lat n).perm_inv u⁻¹ (A.val n))
  map_rel_iff' := forall_congr' fun n => ((s.lat n).perm u).le_iff_le

public def data : LatticeData k R s.latSeq where
  deg := s.deg
  perm := s.perm
  binds A B := ⨅ n, (s.lat n).binds (A.val n) (B.val n)
  manyUnits := (s.lat 0).manyUnits
  mono := fun A B h => le_of_tendsto_of_tendsto' (s.tendsto_deg A) (s.tendsto_deg B)
    fun n => mul_le_mul_of_nonneg_left
      (sub_le_sub_right ((s.lat n).mono (h n)) _) (s.nonneg n)
  modular A B := by
    refine tendsto_nhds_unique
      ((s.tendsto_deg (A ⊓ B)).add (s.tendsto_deg (A ⊔ B)))
      (((s.tendsto_deg A).add (s.tendsto_deg B)).congr fun n => ?_)
    rw [← mul_add, ← mul_add]
    congr 1
    change _ = ((s.lat n).deg (A.val n ⊓ B.val n) - _) +
      ((s.lat n).deg (A.val n ⊔ B.val n) - _)
    linarith [(s.lat n).modular (A.val n) (B.val n)]
  perm_mul u v A := Subtype.ext (funext fun n => (s.lat n).perm_mul ..)
  shift u A B :=
    tendsto_nhds_unique (s.tendsto_sub _ _) ((s.tendsto_sub A B).congr fun n =>
      congrArg (s.scale n * ·) ((s.lat n).shift u (A.val n) (B.val n)).symm)
  unit_binds u A B := by
    rw [Submodule.mem_iInf]
    exact forall_congr' fun n => (s.lat n).unit_binds ..

public lemma perm_val (u : Rˣ) (A : s.latSeq) (n) :
    (s.data.perm u A).val n = (s.lat n).perm u (A.val n) := by exact Eq.refl _

public lemma tendsto_deg_sub (A B : s.latSeq) :
    Tendsto (fun n => s.scale n * ((s.lat n).deg (A.val n) - (s.lat n).deg (B.val n)))
      (hyperfilter ℕ) (𝓝 (s.data.deg A - s.data.deg B)) := s.tendsto_sub A B


lemma act_sup'_aux {P : Type*} [Lattice P] (w : LatticeData k R P)
    {X : System k R} {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → Rˣ)
    (h : Submodule.span k (Set.range fun i => (u i : R)) = X.sub) (A : P) :
    w.act X A = Finset.univ.sup' Finset.univ_nonempty (fun i => w.perm (u i) A) :=
  eq_of_forall_ge_iff fun _ => by rw [w.act_le_gens _ h, Finset.sup'_le_iff]; simp

public section

lemma act_val (X : System k R) (A : s.latSeq) (n) :
    (s.data.act X A).val n = (s.lat n).act X (A.val n) := by
  obtain ⟨_,u,h⟩ := s.data.manyUnits.exists_fin_units X
  rw [act_sup'_aux _ u h, act_sup'_aux _ u h]
  exact Finset.apply_sup'_eq_sup'_comp
    (f := fun i => s.data.perm (u i) A) Finset.univ_nonempty
    (fun B => B.val n) (fun _ _ => rfl)

lemma tendsto_gain (X : System k R) (A : s.latSeq) :
    Tendsto (fun n => s.scale n * (s.lat n).gain X (A.val n))
      (hyperfilter ℕ) (𝓝 (s.data.gain X A)) := by
  simpa only [gain, act_val] using s.tendsto_deg_sub (s.data.act X A) A


variable [∀ n, Nonempty (L n)]

lemma exact_act (X : System k R) (A : s.latSeq)
    (B : ∀ n, L n) (h : ∀ n, (s.lat n).Exact X (A.val n) (B n)) :
    s.data.Exact X A (s.data.act X A) := by
  refine ⟨le_rfl, ?_⟩
  rw [alpha_term]
  refine le_antisymm (s.data.low_le ..) (s.data.le_low fun C =>
    le_of_tendsto_of_tendsto' (s.tendsto_gain X A) (s.tendsto_gain X C) fun n => ?_)
  refine mul_le_mul_of_nonneg_left
    (le_trans ?_ ((s.lat n).low_le ..)) (s.nonneg n)
  rw [← alpha_term, (h n).2]
  exact sub_le_sub_right ((s.lat n).mono (h n).1) _

private lemma same_deg (X : System k R) (n : ℕ) (U V : L n)
    (h : (s.lat n).Exact X U V) :
    (s.lat n).deg ((s.lat n).act X U) = (s.lat n).deg V := by
  refine le_antisymm ((s.lat n).mono h.1) ?_
  have hi := (s.lat n).low_le X U
  rw [← alpha_term, h.2, gain] at hi
  linarith

theorem abs_le (X Y : System k R) {A B C : ∀ n, L n} (hA : s.Moderate A)
    (h : ∀ n, (s.lat n).Exact X (A n) (B n))
    (i : ∀ n, (s.lat n).Exact Y (A n) (C n))
    (b : ℝ) (hb : ∀ n, s.scale n *
      ((s.lat n).deg (B n ⊔ C n) - (s.lat n).deg (B n ⊓ C n)) ≤ b) :
    s.data.alpha |X.term - Y.term| ≤ b := by
  let U : s.latSeq := ⟨A,hA⟩
  let V := s.data.act X U
  let W := s.data.act Y U
  refine ((s.exact_act X U B h).abs_le (s.exact_act Y U C i)).trans
    (le_of_tendsto' (s.tendsto_deg_sub (V ⊔ W) (V ⊓ W)) fun n => ?_)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (s.nonneg n)) (hb n)
  change (s.lat n).deg (V.val n ⊔ W.val n) - (s.lat n).deg (V.val n ⊓ W.val n) ≤ _
  dsimp only [V,W]
  rw [act_val, act_val]
  change (s.lat n).deg ((s.lat n).act X (A n) ⊔ (s.lat n).act Y (A n)) -
    (s.lat n).deg ((s.lat n).act X (A n) ⊓ (s.lat n).act Y (A n)) ≤ _
  linarith [s.same_deg _ n _ _ (h n), s.same_deg _ n _ _ (i n),
    (s.lat n).mono (sup_le_sup (h n).1 (i n).1),
    (s.lat n).modular ((s.lat n).act X (A n)) ((s.lat n).act Y (A n)),
    (s.lat n).modular (B n) (C n)]


omit [∀ n, Nonempty (L n)] in
theorem prices {P : Type} [Ring P] [Algebra k P] (r : Reading k P R)
    (fee : P → ℝ) (h : ∀ u : Rˣ, ∀ n,
      fee (r.eval n (u : R)) / r.weight n =
        s.scale n * (s.lat n).δ (s.base n) ((s.lat n).perm u (s.base n))) :
    r.Prices fee s.data.alpha := by
  have hc (u : Rˣ) : r.cost fee (u : R) =
      s.data.deg (s.root ⊔ s.data.perm u s.root) - s.data.deg s.root := by
    unfold Reading.cost Reading.ultralim
    apply Tendsto.limUnder_eq
    simp_rw [h]
    exact s.tendsto_deg_sub _ _
  rintro _ ⟨u,rfl⟩
  refine (s.data.tendsto_alpha u s.root).congr fun m => ?_
  rw [Reading.dyadic, ← Units.val_pow_eq_pow_val, hc]

end
end Sequence
end OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData

