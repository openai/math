module

public import OAI.NumberTheory.RankCircuits.PF.Cool

/-!
# Relocation inside charts

In nonarchimedean states we can insert a whole metric interval to
realize bounded core sites, very close to their hidden names if present.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


open OAI.NumberTheory.ExtendedRiemannHypothesis WireGeometry Set
open scoped Classical

variable [Price.Geometry]

section
variable {D : Type} {W : Finset D → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)

def OnLine (a b z : D) (x : ℝ) : Prop := p.d a z = x ∧ p.d z b = p.d a b - x

lemma line_bound {a b z y : D} {x r s : ℝ}
    (hl : 0 < p.d a b) (hz : OnLine p a b z x)
    (ha : p.d a y ≤ r) (hb : p.d y b ≤ s) :
    p.d z y ^ 2 ≤
      (1-x/p.d a b)*(r^2-x^2) + (x/p.d a b)*(s^2 - (p.d a b-x)^2) := by
  let t := x/p.d a b
  have ht : t ∈ Icc 0 1 := by
    constructor <;> cash [hz.1,hz.2,p.d_nonneg a z,p.d_nonneg z b]
  have bet : Between p.d a b z t := by constructor <;> cash [hz.1,hz.2]
  have h := Price.Geometry.cat p ht bet y
  rw [p.d_comm b y] at h
  apply h.trans

  have ee : (1-t)*r^2+t*s^2 - t*(1-t)*p.d a b^2 =
      (1-t)*(r^2-x^2) + t*(s^2 - (p.d a b-x)^2) := by
    unfold t; field_simp; ring
  rw [← ee]
  have ha' := pow_le_pow_left₀ (p.d_nonneg ..) ha 2
  have hb' := pow_le_pow_left₀ (p.d_nonneg ..) hb 2
  exact sub_le_sub
    (add_le_add (mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hb' ht.1)) le_rfl

lemma line_dist {a b z y : D} {x u : ℝ}
    (hl : 0 < p.d a b) (hz : OnLine p a b z x) (hy : OnLine p a b y u) :
    p.d z y = |x-u| := by
  apply le_antisymm
  · apply le_of_sq_le_sq _ (abs_nonneg _)
    apply (line_bound p hl hz hy.1.le hy.2.le).trans
    rw [sq_abs]
    apply le_of_eq; field_simp; ring
  cash [p.d_triangle a z y, p.d_triangle a y z,p.d_comm z y,hz.1,hy.1]


lemma line_stable {a b z y : D} {x r : ℝ}
    (hl : 0 < p.d a b) (hz : OnLine p a b z x) (hr : 0 ≤ r)
    (ha : p.d a y ≤ x+r) (hb : p.d y b ≤ p.d a b - x + r) :
    p.d z y ^ 2 ≤ (2*p.d a b + r) * r := by
  have h0 : 0 ≤ x := hz.1 ▸ p.d_nonneg ..
  have h1 : x ≤ p.d a b := by cash [hz.2,p.d_nonneg z b]
  let t := x / p.d a b
  have ht : t ∈ Icc 0 1 := by constructor <;> cash
  let k := (2*p.d a b + r) * r
  have cap (s) (hs : s ≤ p.d a b) : (s+r)^2 - s^2 ≤ k := by cash
  apply (line_bound p hl hz ha hb).trans
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (cap x h1) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (cap _ (by cash)) ht.1))
  cash

end


omit [Price.Geometry] in
lemma pair_diff {D : Type} (d : D → D → ℝ) (comm : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (x y z w) :
    |d x y - d z w| ≤ d x z + d y w := by
  cash [comm x z,comm y w,tri x z y,tri z w y,tri z x w,tri x y w]

namespace Chart

variable (C : Chart S) (n : ℕ) {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}

def Ready (x : S.Site) := x ∈ range S.core → x.1 ∈ C.H

def shift := 10*C.R / N n ^ 2

omit [Price.Geometry] in
@[scoped cash_rule rhs]
lemma shift_pos : 0 < C.shift n := by cash [C.big] unfold [shift]

structure Close (p : QPrice C.Site v na k) (q : QPrice S.Site v na k) : Prop where
  dist {x y} (hx : C.Ready x) (hy : C.Ready y) :
    |q.dist x y - p.dist (C.name x) (C.name y)| ≤ 2*C.shift n
  real {D X : Type} [Finite X] (L : Layout D X) (T : X → K)
      (f : D → S.Site) (hf : ∀ d, C.Ready (f d)) :
    |q.real (L.map f) T - (p.pull C.name).real (L.map f) T| ≤ C.shift n * fmt X
  core : na = true → ∀ x ∈ Icc (-C.R) (C.R-1), ∀ y ∈ Icc (-C.R) (C.R-1),
    q.dist (S.core x) (S.core y) = Dist.dist x y

def l : C.Site := .inl C.L
def r : C.Site := .inl C.U

omit [Price.Geometry] in
lemma Sound.length {C : Chart S} {d} {e} (h : C.Sound d e) :
    C.A ≤ d C.l C.r ∧ d C.l C.r ≤ 3*C.R := by
  have := h.visible C.L C.U
  rw [C.length] at this
  unfold l r
  constructor <;> cash [C.small,C.big] unfold [A,l,r]


lemma relocate (p : QPrice C.Site v na k) (hp : C.Sound p.dist (η n))
    (hv : na = true → IsNonarchimedean v) (hk : 0 ≤ k) :
    ∃ q, C.Close n p q := by
  have hs := (C.shift_pos n).le
  cases na
  · refine ⟨p.pull C.name, ?_, ?_, by simp⟩
    · intro x y hx hy
      rw [QPrice.pull_dist]
      cash
    · intros; cash
  obtain ⟨w,hw,ew⟩ := QPrice.exists_target (hv rfl) hk
  let p₀ := p.toPrice hw ew
  let d := p.dist C.l C.r
  have low : C.A ≤ d := hp.length.1
  have pos : 0 < d := C.Apos.trans_le low
  have high : d ≤ 3*C.R := hp.length.2
  let t (x : ℝ) := min 1 (max 0 ((x+C.R)/d))
  obtain ⟨W,Q,e,b⟩ := Price.Geometry.insert_many p₀ (fun _ => C.l) (fun _ => C.r) t
    (fun _ => ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩)
  let q := QPrice.ofPrice Q hk ew
  have eqd : q.dist = Q.d := by
    funext x y
    exact QPrice.ofPrice_width _ _ _ (by simp)
  have ext (x y) : Q.d (.inl x) (.inl y) = p.dist x y := e.d ..
  have len : Q.d (.inl C.l) (.inl C.r) = d := ext ..
  have hl : 0 < Q.d (.inl C.l) (.inl C.r) := len.symm ▸ pos


  let f (x : S.Site) : C.Site ⊕ ℝ :=
    if x ∈ range S.core then .inr x.1 else .inl (C.name x)
  have fc (x : ℝ) : f (S.core x) = .inr x := by
    unfold f; rw [ite_eq_left (mem_range_self x)]; rfl
  have line x (hx : x ∈ Icc (-C.R) (C.R-1)) :
      OnLine Q (.inl C.l) (.inl C.r) (f (S.core x)) (x+C.R) := by
    have td : t x = (x+C.R)/d := by
      unfold t
      rw [max_eq_right (by cash [hx.1]),min_eq_right (by cash [hx.2,C.small] unfold [A])]
    rw [fc]
    obtain ⟨h1,h2⟩ := b x
    constructor
    · rw [h1,len,td]; cash
    rw [h2,len,td]; cash

  have move (x) (hx : C.Ready x) :
      Q.d (f x) (.inl (C.name x)) ≤ C.shift n := by
    by_cases h : x ∈ range S.core
    swap
    · unfold f; rwa [ite_eq_right h,Q.d_self]
    obtain ⟨y,rfl⟩ := h
    let z : C.H := ⟨y,hx (mem_range_self _)⟩
    change Q.d (f (S.core z)) (.inl (C.name (S.core z))) ≤ _
    rw [C.name_core _ z.property]
    refine le_of_sq_le_sq ((line_stable Q hl
      (line _ ⟨(C.lo z).le,(C.hi z).le⟩) (ηpos n).le
      (by rw [ext]; exact hp.left z)
      (by rw [ext,ext]; exact hp.right z)).trans ?_) hs

    have hn : η n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by cash unfold [N]))
    rw [len,show C.shift n ^ 2 = (10*C.R)^2 * η n by unfold shift η; ring]
    exact mul_le_mul_of_nonneg_right (by cash [C.big]) (ηpos n).le

  refine ⟨q.pull f, ?_,?_,?_⟩
  · intro x y hx hy
    rw [QPrice.pull_dist,eqd,← ext]
    apply (pair_diff _ Q.d_comm Q.d_triangle ..).trans
    exact (add_le_add (move x hx) (move y hy)).trans_eq (two_mul _).symm
  · intro D X _ L T g hg
    have real (M : Layout C.Site X) : q.real (M.map Sum.inl) T = p.real M T :=
      congrArg (WithBot.unbotD 0) (e M T)
    rw [QPrice.pull_real,QPrice.pull_real,← real]
    simp only [← Layout.map_comp]
    exact q.move_le _ _ _ _ (by rw [eqd]; exact fun i _ => move _ (hg i))
  · intro _ x hx y hy
    rw [QPrice.pull_dist,eqd,line_dist Q hl (line x hx) (line y hy),
      add_sub_add_right_eq_sub,Real.dist_eq]


end Chart
end OAI.NumberTheory.RankCircuits.PF
