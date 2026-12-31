module

import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Pair

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.TileH
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Wide
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Payment

/-!
# Funding a budget

Any valid budget is funded by a wide evaluation, i.e., tolerances bound
measured norms (up to a fixed factor), including after passing to subtiles.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open CategoryTheory

variable {k : Type} [Field k] {R B C : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}
  {s t u : P.Tile}

open Forms
namespace TilePrices
variable (T : TilePrices A)
variable {d : Deco B} {f : B ⟶ A.F s}

/-- Closed sublevel sets relative to masks. -/
lemma closed (hf : Wide d f) {m} (hm : d.Trusted m)
    (p : B → ℝ)
    (hp : ∀ x, ∃ D, ∀ y t (h : t ≤ s),
      A.res (split_cut h).right (f x) = A.res (split_cut h).right (f y) →
      p x ≤ T.val t (A.resT h D) + p y)
    (c : ℝ) : m.Closed {x | p x ≤ c} := by
  intro x hx
  have hxc : c < p x := not_le.mp hx
  obtain ⟨D,hD⟩ := hp x
  obtain ⟨δ,hδ,bd⟩ := T.ac D _ (half_pos (sub_pos.mpr hxc))
  obtain ⟨η,hη,h⟩ := hf.tracks hm δ hδ
  refine ⟨η,hη,fun z hz y e (hy : p y ≤ c) => ?_⟩
  let cut := split_cut (A.locus_le (f (m z)))
  have e' := congrArg (A.res cut.right) (congrArg f e)
  simp only [m.compl,map_mul,map_sub,map_one,A.res_off,sub_zero,one_mul] at e'
  have := (hD y _ cut.left e').trans (add_le_add (bd _ cut.left (h z hz)) hy)
  linarith

open Trop

lemma catalog (hf : Wide d f) {c : Cost B} (hc : c.Valid d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x r, (x,r) ∈ c.entries → T.val s (pair k (f x)) ≤ M*r := by
  apply hc.bounded (fun x => T.val s (pair k (f x)))
  · rw [map_zero,pair_zero,map_zero]
  · intro x y
    rw [← _root_.map_add,map_sub,sub_eq_add_neg]
    exact (T.val _).mono (by simpa using pair_add_le k (f x) (-(f y)))
  · intro m hm n
    apply T.closed hf hm
    exact fun x => ⟨pair k (f x), fun y t h e => by
      rw [T.split (split_cut h)]
      refine add_le_add le_rfl (le_trans ?_ (T.mono (pair_nonneg ..) (split_cut h).right))
      unfold Atlas.resT
      rw [map_pair,map_pair]
      exact (congrArg (fun a => T.val _ (pair k a)) e).le⟩

variable [Points k]

/-- Payment bound with constant M, including on all extensions. -/
def Fund (f : B ⟶ A.F s) (b : Budget B) (M : ℝ) : Prop :=
  ∀ {C : CommAlgCat.{0} k} {c : Deco C} {i : B ⟶ C} {t} (h : t ≤ s)
    {g : C ⟶ A.F t}, Wide c g → i ≫ g = f ≫ A.res h →
    ∀ {x r}, b.Pays i c x r → ‖(T.q t).of (Phi.map g x)‖ ≤ M * r

variable {T} in
lemma Fund.self {b M} (h : T.Fund f b M) (hf : Wide d f)
    {x r} (hx : b.Pays (𝟙 B) d x r) :
    ‖(T.q s).of (Phi.map f x)‖ ≤ M * r := h le_rfl hf (by rw [A.id]; rfl) hx

variable [Uncountable k] [Points.HeightAPI k]

lemma fund (hf : Wide d f) {b : Budget B} (hb : b.Valid d) :
    ∃ M : ℝ, 0 < M ∧ T.Fund f b M := by
  obtain ⟨N,hN,h⟩ := T.catalog hf hb
  have hp := b.factorBound_nonneg
  refine ⟨b.factorBound * √N + 1, by positivity,
    fun {C c i t} ht g hg sq x r hx => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx.1)
  apply hx.bound _ (A.many _) (Or.inl ⟨_,hg.mer_mer⟩) hN
  intro y p hy
  refine le_trans ?_ ((T.mono (pair_nonneg ..) ht).trans (h y p hy))
  rw [← ConcreteCategory.comp_apply, sq]
  unfold Atlas.resT
  rw [map_pair]; exact le_rfl

open Filter Topology

omit [Uncountable k] [Points.HeightAPI k] in
/-- Map on raw points. -/
abbrev put (f : B ⟶ A.F s) : Phi B →ₗ[ℚ] T.H s :=
  (T.q s).of.comp (Phi.map f)

lemma symbol_limit (hf : Wide d f) (x : Symbol d) :
    ∃ v, Tendsto (fun n => T.put f (x n)) atTop (𝓝 v) := by
  obtain ⟨b,hb,h⟩ := x.isSymbol.difference
  obtain ⟨M,hM,bound⟩ := T.fund hf hb
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨⟨m,n⟩,h⟩ := eventually_atTop.mp (h (ε/2/M) (by positivity))
  refine ⟨max m n, fun i hi j hj => ?_⟩
  rw [dist_eq_norm,← _root_.map_sub]
  refine (bound.self hf (h (i,j) ⟨le_trans (le_max_left ..) hi,
    le_trans (le_max_right ..) hj⟩)).trans_lt ?_
  rw [mul_div_cancel₀ _ hM.ne']
  exact half_lt_self hε

/-- Symbol reading. -/
def symbol (hf : Wide d f) : Symbol d →ₗ[ℚ] T.H s where
  toFun x := (T.symbol_limit hf x).choose
  map_add' x y := by
    apply tendsto_nhds_unique (T.symbol_limit hf _).choose_spec
    simp_rw [Symbol.add_apply,_root_.map_add]
    exact (T.symbol_limit hf x).choose_spec.add (T.symbol_limit hf y).choose_spec
  map_smul' q x := by
    apply tendsto_nhds_unique (T.symbol_limit hf _).choose_spec
    simp_rw [Symbol.smul_apply,map_smul]
    exact (T.symbol_limit hf x).choose_spec.const_smul _

lemma tendsto_symbol (hf : Wide d f) (x : Symbol d) :
    Tendsto (fun n => T.put f (x n)) atTop (𝓝 (T.symbol hf x)) :=
  (T.symbol_limit hf x).choose_spec

variable {c : Deco C} {g : C ⟶ A.F t} {i : B ⟶ C}

lemma res_put (h : t ≤ s) (sq : i ≫ g = f ≫ A.res h) (p) :
    T.res h (T.put f p) = T.put g (Phi.map i p) := by
  simp only [put,LinearMap.comp_apply,res_of,← Phi.map_comp,sq]

lemma res_symbol (hf : Wide d f) (h : t ≤ s) (hi : d.Hom c i) (hg : Wide c g)
    (sq : i ≫ g = f ≫ A.res h) (x) :
    T.res h (T.symbol hf x) = T.symbol hg (Symbol.map hi x) := by
  apply tendsto_nhds_unique _ (T.tendsto_symbol hg _)
  simp_rw [Symbol.map_apply,← T.res_put h sq]
  exact ((T.res h).continuous.tendsto _).comp (T.tendsto_symbol hf x)

variable {T} in
lemma Fund.tail {b M} (hb : T.Fund f b M)
    (h : t ≤ s) (hg : Wide c g) (sq : i ≫ g = f ≫ A.res h)
    {x r} (hx : b.Tail i x r) :
    ‖T.symbol hg x‖ ≤ M * r :=
  le_of_tendsto (T.tendsto_symbol hg x).norm (Eventually.mono hx (fun _ => hb h hg sq))

lemma symbol_i (hf : Wide d f) (x : Symbol d) :
    T.symbol hf (Symbol.i x) = Complex.I • T.symbol hf x := by
  apply tendsto_nhds_unique (T.tendsto_symbol hf _)
  simp_rw [Symbol.i_apply,put,LinearMap.comp_apply,Phi.map_i,Phi.of_i]
  exact (T.tendsto_symbol hf x).const_smul _

end TilePrices
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
