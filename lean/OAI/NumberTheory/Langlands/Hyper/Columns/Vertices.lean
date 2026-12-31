module

public import OAI.NumberTheory.Langlands.Hyper.Columns.Window
public import OAI.NumberTheory.Langlands.Hyper.Box
public import Mathlib.Logic.Equiv.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Disjointness and vertex decomposition (P3 §22)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}

namespace Columns

open Encodable

/-- Assign columns of all intermediate subsets. -/
def boxFrame : Frame Box where
  w p := ⟨{n | ∃ s, p.core ⊆ s ∧ s ⊆ p.face ∧ encode s = n},
    encode p.core,p.core,le_rfl,p.subset,rfl⟩
  incl u := by
    rintro _ ⟨s,hs,hs',rfl⟩
    exact ⟨s,(leOfHom u).1.trans hs,hs'.trans (leOfHom u).2,rfl⟩

lemma separate (p q : Box) (a : ℕ) (hp : a ∉ p.face) (hq : a ∈ q.core) :
    Disjoint (boxFrame.w p).1 (boxFrame.w q).1 := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s,_,sp,rfl⟩ ⟨t,qt,_,e⟩
  obtain rfl := encode_injective e
  exact hp (sp (qt hq))

variable (D : Columns J)

lemma directed (i j : D.I) : ∃ l, i ≤ l ∧ j ≤ l :=
  let ⟨l,h,e,_⟩ := D.common Set.univ Set.univ_nonempty i j
    (Set.subset_univ _) (Set.subset_univ _)
  ⟨l,h,e⟩

abbrev allNear (i : D.I) : D.Near total := ⟨i,Set.subset_univ _⟩

def origin (L : Sys k C) (i : D.I) : L.obj (D.X i) →ₗ[k] D.Stalk L total :=
  D.germ L _ (D.allNear i)

lemma origin_res {i j : D.I} (e : i ≤ j) (x) :
    D.origin L j (L.res (D.edge e) x) = D.origin L i x :=
  D.germ_res L total (show D.allNear i ≤ D.allNear j from e) x

lemma origin_eq {i j x y} (h : D.origin L i x = D.origin L j y) :
    ∃ l, ∃ e : i ≤ l, ∃ f : j ≤ l, L.res (D.edge e) x = L.res (D.edge f) y :=
  let ⟨l,hi,hj⟩ := D.directed i j
  by
    rw [← D.origin_res hi, ← D.origin_res hj, ← sub_eq_zero, ← map_sub] at h
    obtain ⟨p,e,h⟩ := (D.germ_zero L total (D.allNear l) _).mp h
    change l ≤ p.i at e
    rw [map_sub,sub_eq_zero] at h
    exact ⟨p.i,hi.trans e,hj.trans e,by
      rw [D.edge_trans hi e,D.edge_trans hj e,L.res_comp,L.res_comp]; exact h⟩

variable {D} (M : Perp D L)

def Perpendicular (x y : D.Stalk L total) : Prop :=
  ∃ i u v, M.rel i u v ∧ D.origin L i u = x ∧ D.origin L i v = y

namespace Perpendicular

variable {x y : D.Stalk L total}

lemma zero (y) : Perpendicular M 0 y := by
  obtain ⟨i,v,rfl⟩ := D.represented _ _ y
  exact ⟨i.i,0,v,M.zero ..,map_zero _,rfl⟩

lemma disjoint {i j} (h : Disjoint (D.col i) (D.col j)) (u v) :
    Perpendicular M (D.origin L i u) (D.origin L j v) :=
  let ⟨l,e,f⟩ := D.directed i j
  ⟨l,_,_,M.disjoint e f h u v,D.origin_res e _,D.origin_res f _⟩

variable {M}

lemma symm (h : Perpendicular M x y) : Perpendicular M y x :=
  let ⟨_,_,_,m,x,y⟩ := h
  ⟨_,_,_,M.symm m,y,x⟩

lemma smul (h : Perpendicular M x y) (r : k) : Perpendicular M (r • x) y := by
  obtain ⟨_,_,_,m,rfl,rfl⟩ := h
  exact ⟨_,_,_,M.smul r m,map_smul ..,rfl⟩

lemma add {x'} (h : Perpendicular M x y) (h' : Perpendicular M x' y) :
    Perpendicular M (x+x') y := by
  obtain ⟨i,u,v,m,rfl,rfl⟩ := h
  obtain ⟨j,u',v',m',rfl,y⟩ := h'
  obtain ⟨l,e,f,eq⟩ := D.origin_eq y.symm
  exact ⟨l,_,_,M.add ((M.refine e _ _).mpr m)
    (eq.symm ▸ (M.refine f _ _).mpr m'),
    by rw [map_add,D.origin_res,D.origin_res],D.origin_res e _⟩

lemma diag (h : Perpendicular M x x) :
    ∃ i u, M.rel i u u ∧ D.origin L i u = x := by
  obtain ⟨i,u,v,m,rfl,e⟩ := h
  obtain ⟨l,f,g,eq⟩ := D.origin_eq e
  have mm := (M.refine f u v).mpr m
  rw [eq] at mm
  exact ⟨l,_,mm,D.origin_res f _⟩

end Perpendicular

/-- Span of origins from faces not meeting vertex a. -/
def missing (D : Columns J) (L : Sys k C) (a : ℕ) : Submodule k (D.Stalk L total) :=
  Submodule.span k {z | ∃ (p : Box) (i : D.Near (boxFrame.w p)), a ∉ p.face ∧
    ∃ u, D.origin L i.i u = z}

lemma missing_perpendicular (q : Box) (j : D.Near (boxFrame.w q)) (v)
    (a) (ha : a ∈ q.core) {z} (hz : z ∈ D.missing L a) :
    Perpendicular M z (D.origin L j.i v) := by
  induction hz using Submodule.span_induction with
  | zero => exact .zero ..
  | smul _ _ _ h => exact h.smul _
  | add _ _ _ _ hx hy => exact hx.add hy
  | mem _ h =>
    obtain ⟨p,i,h,u,rfl⟩ := h
    exact .disjoint M ((separate p q a h ha).mono i.ok j.ok) u v

lemma missing_all {z} (hz : ∀ a, z ∈ D.missing L a) :
    ∃ i u, M.rel i u u ∧ D.origin L i u = z := by
  have aux (x) (hx : x ∈ D.missing L 0) : Perpendicular M x z := by
    induction hx using Submodule.span_induction with
    | zero => exact .zero ..
    | smul _ _ _ h => exact h.smul _
    | add _ _ _ _ hx hy => exact hx.add hy
    | mem _ h =>
      obtain ⟨p,i,_,u,rfl⟩ := h
      obtain ⟨a,ha⟩ := p.inhabited
      exact (missing_perpendicular M p i u a ha (hz a)).symm
  exact (aux z (hz 0)).diag

variable {U : Type*} [AddCommGroup U] [Module k U]

lemma factor {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] U) (g : V →ₗ[k] W) (h : g.ker ≤ f.ker) :
    ∃ p : W →ₗ[k] U, ∀ x, p (g x) = f x := by
  obtain ⟨p,hp⟩ := ((g.ker.liftQ f h) ∘ₗ g.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨p, fun x => (LinearMap.congr_fun hp ⟨g x,x,rfl⟩).trans ?_⟩
  erw [LinearMap.comp_apply,LinearEquiv.coe_coe,g.quotKerEquivRange_symm_apply_image]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Vertex decomposition on origins. -/
lemma decompose (label : D.Stalk L total →ₗ[k] U)
    (h : ∀ i x, M.rel i x x → label (D.origin L i x) = 0) :
    ∃ v : ℕ → D.Stalk L total →ₗ[k] U, ∀ p (i : D.Near (boxFrame.w p)) x,
      (∀ a, a ∉ p.face → v a (D.origin L i.i x) = 0) ∧
      ∑ a ∈ p.face, v a (D.origin L i.i x) = label (D.origin L i.i x) := by
  let Q a := D.Stalk L total ⧸ D.missing L a
  let g : D.Stalk L total →ₗ[k] (∀ a, Q a) := LinearMap.pi fun a => (D.missing L a).mkQ
  have ker z a : g z a = 0 ↔ z ∈ D.missing L a := Submodule.Quotient.mk_eq_zero _
  obtain ⟨f,hf⟩ := factor label g (by
    intro z hz
    change g z = 0 at hz
    obtain ⟨i,u,m,rfl⟩ := missing_all M (fun a => (ker z a).mp (congrFun hz a))
    exact h i u m)
  refine ⟨fun a => f ∘ₗ LinearMap.single k Q a ∘ₗ LinearMap.proj a ∘ₗ g, ?_⟩
  intro p i x
  have supp (a) (ha : a ∉ p.face) : g (D.origin L i.i x) a = 0 :=
    (ker _ _).mpr (Submodule.subset_span ⟨p,i,ha,x,rfl⟩)
  simp only [LinearMap.comp_apply, LinearMap.proj_apply]
  constructor
  · intro a ha
    rw [supp a ha,map_zero,map_zero]
  · rw [← map_sum, ← hf]
    refine congrArg f (funext fun a => ?_)
    rw [Finset.sum_apply,Finset.sum_eq_single a]
    · rw [LinearMap.single_apply,Pi.single_eq_same]
    · intro b _ h; rw [LinearMap.single_apply,Pi.single_eq_of_ne h.symm]
    · intro ha; rw [supp a ha,map_zero]; rfl

end Columns
end OAI.NumberTheory.Langlands.Hyper
