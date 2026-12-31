module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Quotes

/-!
# Finite charges and degree values
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
open Voice Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}


variable {K l u w r : ℝ}
variable {C : Type} [Fintype C]
namespace Parlor
open scoped NNReal

variable {x : M.Rect ι κ} {y : M.Rect ι C}

lemma charge_mono {r s r' s'} (h : 0 ≤ r+s) (hr : r ≤ r') (hs : s ≤ s') :
    P.charge x r s α ≤ P.charge x r' s' α :=
  Finset.sum_le_sum fun _ _ => toll.mono _ h hr hs _

namespace Quoted

lemma limit (h : P.Quoted x α K) :
    Tendsto (fun r : ℝ≥0 => P.charge x r r α) atTop (𝓝 K) := by
  refine tendsto_order.mpr ⟨?_,fun _ h' => .of_forall (fun r => (h.cap r.2 r.2).trans_lt h')⟩
  intro k hk
  obtain ⟨r,hr,t⟩ := h.tight k hk
  filter_upwards [eventually_ge_atTop (⟨r,hr⟩ : ℝ≥0)] with s hs
  exact t.trans_le (charge_mono (add_nonneg hr hr) hs hs)

lemma unique (h : P.Quoted x α K) (g : P.Quoted x α l) : K = l :=
  tendsto_nhds_unique h.limit g.limit

lemma ofLimit (h : Tendsto (fun r : ℝ≥0 => P.charge x r r α) atTop (𝓝 K)) :
    P.Quoted x α K where
  cap := by
    intro r s hr hs
    refine ge_of_tendsto h ?_
    filter_upwards [eventually_ge_atTop (⟨r,hr⟩ : ℝ≥0), eventually_ge_atTop (⟨s,hs⟩ : ℝ≥0)]
      with z h1 h2
    exact charge_mono (add_nonneg hr hs) h1 h2
  tight := by
    intro k hk
    obtain ⟨r,hr⟩ := (h.eventually (eventually_gt_nhds hk)).exists
    exact ⟨r,r.2,hr⟩

lemma finite_bound (h : ∀ r, 0 ≤ r → P.charge x r r α ≤ K) (j : κ) :
    (↑(-K):EReal) ≤ P.main (fun i => x i j) α := by
  refine ge_of_tendsto (toll.limit _ _) (.of_forall fun r => ?_)
  rw [EReal.coe_le_coe_iff, neg_le_neg_iff]
  refine le_trans ?_ (h r r.2)
  apply Finset.single_le_sum (f := fun j => toll (P.main (fun i => x i j)) _ _ α)
    (fun j _ => toll.nonneg _ (P.hires _).nonpos r.2 r.2 _) (Finset.mem_univ j)

lemma finite (h : P.Quoted x α K) (j : κ) :
    P.main (fun i => x i j) α ≠ ⊥ :=
  ((EReal.bot_lt_coe _).trans_le (finite_bound (fun _ hr => h.cap hr hr) j)).ne'

lemma ofValues {k : κ → ℝ} (h : ∀ j, P.main (fun i => x i j) α = ↑(k j)) :
    P.Quoted x α (-(∑ j, k j)) := by
  apply ofLimit
  rw [← Finset.sum_neg_distrib]
  apply tendsto_finsetSum
  intro j _
  have t := toll.limit (P.main (fun i => x i j)) α
  rw [h, EReal.tendsto_coe] at t
  simpa using t.neg

lemma ofFinite (h : ∀ j, P.main (fun i => x i j) α ≠ ⊥) :
    P.Quoted x α (-(∑ j, (P.main (fun i => x i j) α).toReal)) :=
  ofValues fun j => (EReal.coe_toReal (Degree.ne_top _ _) (h j)).symm

lemma le_of_bound (q : P.Quoted x α l) (h : ∀ r, 0 ≤ r → P.charge x r r α ≤ K) : l ≤ K :=
  le_of_tendsto q.limit (.of_forall fun r => h r r.2)

lemma ofBound (h : ∀ r, 0 ≤ r → P.charge x r r α ≤ K) :
    ∃ l, P.Quoted x α l ∧ l ≤ K := by
  have q := ofFinite (fun j => ((EReal.bot_lt_coe _).trans_le (finite_bound h j)).ne')
  exact ⟨_, q, q.le_of_bound h⟩

lemma col_iff (z : M.Probe ι) :
    P.Quoted (M.col z) α K ↔ P.main z α = ↑(-K) := by
  constructor
  · intro h
    have t := h.unique (ofFinite h.finite)
    simp [t, EReal.coe_toReal (Degree.ne_top _ _)
      (show P.main z α ≠ ⊥ from h.finite ())]
  · intro h
    simpa using ofValues (x := M.col z) (fun _ => h)

lemma equiv (q : P.Quoted x α K) (e : C ≃ κ) :
    P.Quoted (x.submatrix id e) α K := by
  apply ofLimit
  exact q.limit.congr' (.of_forall fun r =>
    (e.sum_comp (fun j => toll (P.main (fun i => x i j)) r r α)).symm)

lemma joint (q : P.Quoted x α K) (t : P.Quoted y α l) :
    P.Quoted (fromCols x y) α (K+l) := by
  apply ofLimit
  refine (q.limit.add t.limit).congr' (.of_forall fun r => ?_)
  simp [charge, Fintype.sum_sum_type]

end Quoted
end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
