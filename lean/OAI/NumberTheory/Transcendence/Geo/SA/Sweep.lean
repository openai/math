module

public import OAI.NumberTheory.Transcendence.Geo.SA.Layer
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Sweep by a polynomial

On a cylinder, a polynomial of constant vertical degree gives a continuous
semialgebraic stack of levels containing all of its real roots. Thus all
the (continuous) factors have constant sign within open gaps over any given
base point.

Rather than complex roots and sorting, we induct using Rolle. On each closed
gap from the inductive hypothesis applied to the derivative, split at a
minimizer of the absolute polynomial value. It is unique: two values with
opposite signs enclose a better point; two equal values contradict Rolle.
Thus we have a continuous level (closed graph and compactness), including at
collapsed intervals. No roots remain interior to the new gaps.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Geo.Cut

open Set Topology
open scoped unitInterval

variable {k : Set ℝ} {X : Type} [TopologicalSpace X] [SACoord X]

section Minimum


private lemma selector {a b : X → I} (ca : Continuous a) (cb : Continuous b)
    (ha : SA k a) (hb : SA k b) (hab : ∀ x, a x ≤ b x)
    {f : X × I → ℝ} (cf : Continuous f) (hf : SA k f)
    (hi : ∀ x, InjOn (fun y => f (x,y)) (Icc (a x) (b x))) :
    ∃ s : X → I, Continuous s ∧ SA k s ∧ (∀ x, s x ∈ Icc (a x) (b x)) ∧
      ∀ x y, y ∈ Icc (a x) (b x) → f (x,y) = 0 → y = s x := by
  -- Value of minimum absolute value: clip zero to the interval between
  -- endpoint values. Indeed this is the image interval by injectivity.
  let t x := max (min (f (x,a x)) (f (x,b x))) (min (max (f (x,a x)) (f (x,b x))) 0)
  have ct : Continuous t := by unfold t; fun_prop
  have cx (x) : Continuous (fun y => f (x,y)) := by fun_prop
  choose s hs he using fun x =>
    show t x ∈ (fun y => f (x,y)) '' Icc (a x) (b x) by
      rw [← uIcc_of_le (hab x)]
      apply intermediate_value_uIcc (cx x).continuousOn
      exact ⟨le_max_left _ _, max_le ((min_le_left ..).trans (le_max_left ..)) (min_le_left ..)⟩

  have eq (x y) : s x = y ↔ y ∈ Icc (a x) (b x) ∧ f (x,y) = t x :=
    ⟨by rintro rfl; exact ⟨hs x,he x⟩, fun ⟨hy,h⟩ => hi x (hs x) hy ((he x).trans h.symm)⟩
  have hc : IsClosed {z : X × I | s z.1 = z.2} := by
    simp only [eq, mem_Icc, Set.ofPred_and]
    exact ((isClosed_le (ca.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (cb.comp continuous_fst))).inter
      (isClosed_eq cf (ct.comp continuous_fst))
  have cs : Continuous s := continuous_iff_isClosed.mpr fun A hA => by
    rw [show s ⁻¹' A = Prod.fst '' ({z : X × I | s z.1 = z.2} ∩ Prod.snd ⁻¹' A)
      by ext; simp]
    exact isClosedMap_fst_of_compactSpace _ (hc.inter (hA.preimage continuous_snd))
  refine ⟨s,cs,SA.of_iff _ ?_ eq,hs,?_⟩
  · unfold t; sadef
  · intro x y hy h
    have h0 : 0 ∈ uIcc (f (x,a x)) (f (x,b x)) := by
      rw [← h, mem_uIcc]
      rcases (cx x).continuousOn.strictMonoOn_of_injOn_Icc' (hab x) (hi x) with e | e
      · exact .inl (e.monotoneOn.mapsTo_Icc hy)
      · exact .inr (e.antitoneOn.mapsTo_Icc hy)
    refine ((eq x y).mpr ⟨hy,h.trans ?_⟩).symm
    unfold t
    rw [min_eq_right h0.2, max_eq_right h0.1]

end Minimum


variable {J : Type} [LinearOrder J]

private def refineTile (g : Tile J) (s : J → I)
    (hs : ∀ j, s j ∈ Icc (g.lo j) (g.hi j)) : Tile (Lex (J × Bool)) where
  lo p := cond (ofLex p).2 (s (ofLex p).1) (g.lo (ofLex p).1)
  hi p := cond (ofLex p).2 (g.hi (ofLex p).1) (s (ofLex p).1)
  le := by
    intro p
    obtain ⟨⟨j,_|_⟩,rfl⟩ := toLex.surjective p
    · exact (hs j).1
    · exact (hs j).2
  order := by
    intro p q h
    obtain ⟨⟨i,u⟩,rfl⟩ := toLex.surjective p
    obtain ⟨⟨j,v⟩,rfl⟩ := toLex.surjective q
    rcases Prod.Lex.lt_iff.mp h with h|⟨h,h'⟩
    · have e : g.hi i ≤ g.lo j := g.order h
      exact (show cond u (g.hi i) (s i) ≤ g.hi i by cases u; exact (hs i).2; exact le_rfl).trans
        (e.trans (show g.lo j ≤ cond v (s j) (g.lo j) by cases v; exact le_rfl; exact (hs j).1))
    · change i = j at h
      subst j
      change u < v at h'
      obtain ⟨rfl,rfl⟩ := Bool.lt_iff.mp h'
      exact le_rfl
  cover y := by
    obtain ⟨j,ha,h₁,h₂⟩ := g.cover y
    rcases (hs j).1.eq_or_lt with h|h
    · exact ⟨toLex (j,true), h ▸ ha, h ▸ h₁, h₂⟩
    rcases le_or_gt y (s j) with h'|h'
    · exact ⟨toLex (j,false),h,h₁,h'⟩
    · exact ⟨toLex (j,true),h'.trans_le h₂,h'.le,h₂⟩

@[expose] public def Swept (k : Set ℝ) (f : X × I → ℝ) : Prop :=
  ∃ (J : Type) (_ : Finite J) (_ : LinearOrder J) (g : X → Tile J), Regular k g ∧
    ∀ x j, ∀ y ∈ Ioo ((g x).lo j) ((g x).hi j), f (x,y) ≠ 0

private lemma Swept.of_ne {f : X × I → ℝ} (hf : ∀ z, f z ≠ 0) : Swept k f := by
  let g : Tile Unit := {
    lo _ := 0
    hi _ := 1
    le _ := proper_I.le
    order := fun _ _ h => (h.ne rfl).elim
    cover y := ⟨(),proper_I,zero_le_I y,le_one_I y⟩ }
  exact ⟨_,inferInstance,_,fun _ => g,
    ⟨fun _ => continuous_const, fun _ => continuous_const, fun _ => sa_zero_I, fun _ => sa_one_I⟩,
    fun _ _ _ _ => hf _⟩

private lemma Swept.of_inj [Finite J] {g : X → Tile J} (hg : Regular k g)
    {f : X × I → ℝ} (cf : Continuous f) (hf : SA k f)
    (hi : ∀ j x, InjOn (fun y => f (x,y)) (Icc ((g x).lo j) ((g x).hi j))) :
    Swept k f := by
  choose s cs ss hs he using fun j =>
    selector (hg.c_lo j) (hg.c_hi j) (hg.sa_lo j) (hg.sa_hi j)
      (fun x => (g x).le j) cf hf (hi j)
  refine ⟨_,Finite.of_equiv _ toLex,_,fun x => refineTile (g x) (fun j => s j x) (fun j => hs j x), ?_,?_⟩
  · constructor <;> intro p <;> obtain ⟨⟨j,_|_⟩,rfl⟩ := toLex.surjective p
    · exact hg.c_lo _
    · exact cs _
    · exact cs _
    · exact hg.c_hi _
    · exact hg.sa_lo _
    · exact ss _
    · exact ss _
    · exact hg.sa_hi _
  · intro x p y hy h
    obtain ⟨⟨j,_|_⟩,rfl⟩ := toLex.surjective p
    · change y ∈ Ioo _ (s j x) at hy
      exact hy.2.ne (he j x y ⟨hy.1.le,hy.2.le.trans (hs j x).2⟩ h)
    · change y ∈ Ioo (s j x) _ at hy
      exact hy.1.ne' (he j x y ⟨(hs j x).1.trans hy.1.le,hy.2.le⟩ h)

open Polynomial


private lemma vertical_inj (p : ℝ[X]) (a b : I)
    (h : ∀ t ∈ Ioo a b, (derivative p).eval (t : ℝ) ≠ 0) :
    InjOn (fun y : I => p.eval (y : ℝ)) (Icc a b) := by
  have ne (x y : I) (hx : a ≤ x) (hy : y ≤ b) (lt : x < y)
      (e : p.eval (x : ℝ) = p.eval (y : ℝ)) : False := by
    obtain ⟨t,⟨h₁,h₂⟩,he⟩ := exists_hasDerivAt_eq_zero (show (x : ℝ) < y from lt)
      p.continuous.continuousOn e (fun z _ => p.hasDerivAt z)
    let u : I := ⟨t,x.property.1.trans h₁.le, h₂.le.trans y.property.2⟩
    exact h u ⟨hx.trans_lt h₁,lt_of_lt_of_le h₂ hy⟩ he
  exact fun x hx y hy e => le_antisymm (le_of_not_gt fun lt => ne y x hy.1 hx.2 lt e.symm)
    (le_of_not_gt fun lt => ne x y hx.1 hy.2 lt e)

private lemma nz (p : ℝ[X]) (h : p.degree = 0) (t : ℝ) : p.eval t ≠ 0 := by
  rw [eq_C_of_degree_le_zero h.le, eval_C]
  intro e
  rw [eq_C_of_degree_le_zero h.le, e, map_zero, degree_zero] at h
  exact WithBot.bot_ne_coe h

private lemma lower {d : ℕ} (p : ℝ[X]) (h : p.degree = ↑(d+1 : ℕ)) :
    (derivative p).degree = ↑d := by
  have e : p.natDegree = d + 1 := by rw [natDegree, h]; rfl
  rw [degree_derivative (by omega), e, Nat.add_sub_cancel]

public theorem Swept.of_polynomial {R : Type} [CommRing R] (e : X → R →+* ℝ)
    (ce : ∀ r, Continuous (fun x => e x r)) (he : ∀ r, SA k (fun x => e x r))
    (p : R[X]) (d : ℕ) (hp : ∀ x, (p.map (e x)).degree = ↑d) :
    Swept k (fun z => (p.map (e z.1)).eval z.2.val) := by
  induction d generalizing p with
  | zero => exact .of_ne (fun z => nz _ (hp z.1) _)
  | succ d ih =>
    obtain ⟨J,_,_,g,hg,h⟩ := ih (derivative p) fun x => by
      rw [← derivative_map]; exact lower _ (hp x)
    apply Swept.of_inj hg
    · simp only [eval_map, eval₂_eq_sum_range]
      refine continuous_finsetSum _ fun i _ => ((ce _).comp continuous_fst).mul (by fun_prop)
    · simp only [eval_map, eval₂_eq_sum_range]
      sadef
    · intro j x
      exact vertical_inj (p.map (e x)) _ _ (by rw [derivative_map]; exact h x j)

/-- A sweep of a product allows modeling the cylinder respecting all
sign-test colors. -/
public theorem Tri.positive [CompactSpace X] (t : Tri k X)
    {B : Type} (s : Finset B) (f : B → X × I → ℝ)
    (cf : ∀ b, Continuous (f b)) (hf : ∀ b, SA k (f b))
    (h : Swept k (fun z => ∏ b ∈ s, f b z)) :
    ∃ (ι : Type) (_ : Finite ι) (e : X × I → ι → I),
      Model k e ∧ ∀ b ∈ s, Detect e (fun z => 0 < f b z) := by
  obtain ⟨J,_,_,g,hg,h⟩ := h
  have mono (b : s) (x j) (y z : I)
      (hy : y ∈ Ioo ((g x).lo j) ((g x).hi j))
      (hz : z ∈ Ioo ((g x).lo j) ((g x).hi j)) (h₁ : 0 < f b (x,y)) :
      0 < f b (x,z) := by
    by_contra! h₂
    obtain ⟨w,hw,he⟩ := isPreconnected_Ioo.intermediate_value (f := fun u => f b (x,u))
      hz hy ((cf _).comp (by fun_prop)).continuousOn (show 0 ∈ Icc _ _ from ⟨h₂,h₁.le⟩)
    exact Finset.prod_ne_zero_iff.mp (h x j w hw) b b.property he
  obtain ⟨ι,_,e,m,h⟩ := t.layer hg (fun (b : s) z => 0 < f b z) (by sadef)
    (fun b x j y hy z hz => ⟨mono b x j y z hy hz, mono b x j z y hz hy⟩)
  exact ⟨ι,inferInstance,e,m,fun b hb => h ⟨b,hb⟩⟩

end OAI.NumberTheory.Transcendence.Geo.Cut
