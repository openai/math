module

public import OAI.NumberTheory.RankCircuits.Scene.Prices
public import OAI.NumberTheory.RankCircuits.PF.Calibration

/-! Finite footprints; markets calibrated on visible names. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


structure Chart (S : Scene) where
  V : Finset S.Site
  H : Finset ℝ
  R : ℝ
  ε : ℝ
  d : V → V → ℝ
  P : Market V (V ⊕ H)
  big : 2 ≤ R
  pos : 0 < ε
  small : ε < 1
  left : S.core (-R) ∈ V
  right : S.core R ∈ V
  named (x : H) : S.core x ∈ V
  lo (x : H) : -R < x.val
  hi (x : H) : x.val < R - 1
  exact_d (x y : V) (r) : Scene.Step x.val y.val r → d x y = r
  inc : P.inc = Sum.inl
  calibrated : Calibrated P d (ε/100)

namespace Chart

open scoped Classical
variable (C : Chart S)


def L : C.V := ⟨_,C.left⟩
def U : C.V := ⟨_,C.right⟩

abbrev Site := C.V ⊕ C.H

instance : Nonempty C.V := ⟨C.L⟩

def A := 2*C.R - C.ε

@[scoped cash_rule rhs]
lemma Apos : 0 < C.A := by cash [C.big,C.small] unfold [A]

lemma length : C.d C.L C.U = 2*C.R := by
  rw [C.exact_d C.L C.U _ (Scene.Step.core (-C.R) C.R), Real.dist_eq]
  cash [C.big]

def visible (x : S.Site) : C.V := if h : x ∈ C.V then ⟨x,h⟩ else C.L

lemma visible_val (x : S.Site) (h : x ∈ C.V) : (C.visible x).val = x := by
  simp [visible,h]

def name (x : S.Site) : C.Site :=
  if h : x.1 ∈ C.H ∧ x ∈ Set.range S.core then Sum.inr ⟨x.1,h.1⟩
  else Sum.inl (C.visible x)

lemma name_core (x : ℝ) (h : x ∈ C.H) : C.name (S.core x) = Sum.inr ⟨x,h⟩ := by
  rw [name,dite_eq_left (show (S.core x).1 ∈ C.H ∧ _ from ⟨h,x,rfl⟩)]
  rfl

lemma name_off (x : S.Site) (h : x ∉ Set.range S.core) :
    C.name x = Sum.inl (C.visible x) := by simp [name,h]


lemma exists_chart (h : S.ModularPrices) (s : Finset S.Site) (H : Finset ℝ)
    (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Chart S, s ⊆ C.V ∧ C.H = H ∧ r ≤ C.R ∧ C.ε * C.R ≤ δ := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun x : H => |x.val|)).bddAbove
  let R := max (max r 2) (b+2)
  have big : 2 ≤ R := by cash
  let ε := min (1/2) (δ/R)
  have pos : 0 < ε := by cash

  let V := insert (S.core (-R)) (insert (S.core R) (s ∪ H.image S.core))
  let L : V := ⟨S.core (-R),by simp [V]⟩
  let U : V := ⟨S.core R,by simp [V]⟩
  obtain ⟨d,hd,ex⟩ := h V
  have hs : 0 < ∑ e : V × V, d e.1 e.2 := by
    obtain ⟨_,p,_,eq⟩ := hd
    apply Finset.sum_pos'
    · intro e _
      rw [eq]; exact p.width_nonneg _ (by simp)
    · refine ⟨(L,U),Finset.mem_univ _,?_⟩
      rw [ex L U _ (Scene.Step.core (-R) R),Real.dist_eq]
      cash

  have : Nonempty V := ⟨L⟩
  obtain ⟨P,i,cal⟩ := calibrate (Sum.inl : V → V ⊕ H)
    ⟨Sum.elim id (fun _ => L),rfl⟩ hd hs (by cash : 0 < ε/100)

  have named (x : H) : S.core x ∈ V := by
    have : S.core x ∈ H.image S.core := Finset.mem_image_of_mem _ x.property
    simp only [V, Finset.mem_insert, Finset.mem_union,this,or_true]
  have bx (x : H) : |x.val| ≤ b := hb (Set.mem_range_self x)
  refine ⟨⟨V,H,R,ε,d,P,big,pos,by cash,L.prop,U.prop,named,
    fun x => by cash [bx x],fun x => by cash [bx x],ex,i,cal⟩,
    (show s ⊆ V from fun x hx => by simp [V,hx]),rfl,
    (show r ≤ R by cash),(show ε * R ≤ δ by cash)⟩

end Chart

structure Atlas (S : Scene) where
  u : Ultrafilter (Chart S)
  visible (x : S.Site) : ∀ᶠ C in u.toFilter, x ∈ C.V
  hidden (x : ℝ) : ∀ᶠ C in u.toFilter, x ∈ C.H
  large (r) : ∀ᶠ C in u.toFilter, r ≤ C.R
  precise (δ : ℝ) (h : 0 < δ) : ∀ᶠ C in u.toFilter, C.ε * C.R ≤ δ

lemma atlas (h : S.ModularPrices) : Nonempty (Atlas S) := by
  classical
  let I := Finset S.Site × Finset ℝ × ℝ
  choose C v hd l p using fun i : I =>
    Chart.exists_chart h i.1 i.2.1 i.2.2 (by cash : 0 < 1 / max 1 i.2.2)
  let u : Ultrafilter I := Ultrafilter.of atTop
  have tails (i) : ∀ᶠ j in u.toFilter, i ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop _)
  refine ⟨u.map C,fun x => ?_,fun x => ?_,fun r => ?_,fun δ hδ => ?_⟩

  · exact (tails ({x},∅,0)).mono fun i hi => v i (hi.1 (Finset.mem_singleton_self _))
  · change ∀ᶠ i in u.toFilter, x ∈ (C i).H
    simp only [hd]
    exact (tails (∅,{x},0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self _)
  · change ∀ᶠ i in u.toFilter, r ≤ (C i).R
    exact (tails (∅,∅,r)).mono fun i hi => le_trans hi.2.2 (l i)
  · change ∀ᶠ i in u.toFilter, (C i).ε * (C i).R ≤ δ
    filter_upwards [tails (∅,∅,δ⁻¹)] with i hi
    have : δ⁻¹ ≤ i.2.2 := hi.2.2
    cash [p i]

end OAI.NumberTheory.RankCircuits.PF
