module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Marker.MarkerUpper
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Marker.Swell.MarkerDiag

/-!
# Suitable positions including diagonal grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED ED.Torsion ED.Code
open scoped Ac Space Matrix

namespace Marker

open Filter Matrix Swell Turn

variable {n Λ : Type} [Fintype n] {T : Shifts Λ n}

lemma pull_symm {T : Matrix n n ℤ} (h : T.IsSymm) (L : Rows₂ n) :
    (Lᵀ * T * L).IsSymm := by simp [Matrix.IsSymm,h.eq,Matrix.mul_assoc]

lemma shifted_symm {L B l} (hs : (T l).IsSymm) (hb : B.IsSymm) :
    (shifted T L B l).IsSymm :=
  hb.add (pull_symm hs L)

lemma Suitable.wide {L B} (h : Suitable T L B) (l) {p} (hp : p ≠ 0) :
    wide T l (L *ᵥ p) (deg (shifted T L B l) p) := by
  have e l : deg (shifted T L B l) p = deg B p + deg (T l) (L *ᵥ p) := by
    rw [shifted, deg_add, deg_pull]
  rw [e,Marker.wide,add_sub_cancel_right]
  exact ⟨h.pos.2 p hp,fun l => e l ▸ (h.each l).2 p hp⟩

lemma positive_large {B : W₂} (hs : B.IsSymm) :
    ∀ᶠ d in atTop, Positive (diag₂ d+B) := by
  filter_upwards [large B] with d h
  exact ⟨h.1,deg_pos ((diag_symm d).add hs) h.1 h.2⟩

lemma suitable_diag [Fintype Λ] (hs : ∀ l, (T l).IsSymm) (l)
    {p q : n → ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ L B d, Suitable T L B ∧ shifted T L B l = diag₂ d ∧ L *ᵥ r = p ∧ L *ᵥ b = q := by
  let L : Rows₂ n := Matrix.of fun i => ![p i, q i]
  let E := -(Lᵀ * T l * L)
  have hsE : E.IsSymm := (pull_symm (hs l) L).neg
  obtain ⟨d,h,h'⟩ := ((positive_large hsE).and (eventually_all.mpr (fun i =>
    positive_large (shifted_symm (L := L) (hs i) hsE)))).exists
  refine ⟨L,diag₂ d+E,d,⟨?_,(diag_symm d).add hsE,h,?_⟩,?_,?_,?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i
    rw [shifted,add_assoc]
    exact h' i
  · simp [shifted,E]
  · funext i; simp [L,mulVec,dotProduct,r,Fin.sum_univ_two]
  · funext i; simp [L,mulVec,dotProduct,b,Fin.sum_univ_two]

lemma rb_ne : r+b ≠ 0 := fun h => by simpa [r,b] using congrFun h 0
lemma deg_rd (d) : deg (diag₂ d) r = d := deg_r _
lemma deg_bd (d) : deg (diag₂ d) b = d := by
  simp [diag₂,b,deg,mulVec,dotProduct,Fin.sum_univ_two]
lemma deg_rbd (d) : deg (diag₂ d) (r+b) = d+d := by
  simp [diag₂,r,b,deg,mulVec,dotProduct,Fin.sum_univ_two]

omit [Fintype n] in
lemma diag_laws [Division] [TorsionData] [Phases]
    {C : Ac.{0}} [Abel C] [Space C] {X : C}
    {A : Curves n X} {L : Rows₂ n} {d S} (h : Section A L (diag₂ d) S)
    {p q} (hp : p ≠ 0) (hq : q ≠ 0) (hr : L *ᵥ r = p) (hb : L *ᵥ b = q) :
    (∀ f ∈ S, ∀ t, (fun s => f ![s,t]) ∈ A p d 0) ∧
    (∀ f ∈ S, ∀ s, (fun t => f ![s,t]) ∈ A q d 0) ∧
    ∀ f ∈ S, ∀ a c, Line A (p+q) (d+d) (d*a+d*c) (fun s => f ![s+a,s+c]) := by
  refine ⟨?_,?_,?_⟩
  · intro f hf t
    have e := h _ r_ne ![0,t] f hf
    have tw : twist (diag₂ d) 0 r ![0,t] = 0 := by
      simp [twist,r,diag₂,mulVec,dotProduct,Fin.sum_univ_two]
    have al (s) : along r ![0,t] s = ![s,t] := by
      funext i; fin_cases i <;> simp [along,r]
    simp only [hr,deg_rd,tw,al] at e
    exact e.mem hp
  · intro f hf s
    have e := h _ b_ne ![s,0] f hf
    have tw : twist (diag₂ d) 0 b ![s,0] = 0 := by
      simp [twist,b,diag₂,mulVec,dotProduct,Fin.sum_univ_two]
    have al (t) : along b ![s,0] t = ![s,t] := by
      funext i; fin_cases i <;> simp [along,b]
    simp only [hb,deg_bd,tw,al] at e
    exact e.mem hq
  · intro f hf a c
    have tw : twist (diag₂ d) 0 (r+b) ![a,c] = d*a+d*c := by
      simp [twist,r,b,diag₂,mulVec,dotProduct,Fin.sum_univ_two]
    have al (s) : along (r+b) ![a,c] s = ![s+a,s+c] := by
      funext i; fin_cases i <;> simp [along,b,r,vecHead,vecTail,add_comm]
    simpa only [mulVec_add,hr,hb,deg_rbd,tw,al] using h _ rb_ne ![a,c] f hf

variable [Division] [TorsionData] [Phases]
variable {C : Ac.{0}} [Abel C] [Space C] [Measured C]

omit [Fintype n] in
lemma diag_surface {X : C} {A : Curves n X} {L : Rows₂ n} {d S}
    (h : Section A L (diag₂ d) S) {p q} (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : L *ᵥ r = p) (hb : L *ᵥ b = q)
    (hm : S.mass = ((diag₂ d).det : ℝ) * len C X)
    (ha : Perfect (A p d 0) d) (hc : Perfect (A q d 0) d) :
    Surface A p q d d S := by
  obtain ⟨row,col,dg⟩ := diag_laws h hp hq hr hb
  refine ⟨row _,col _,dg _,?_⟩
  intro I J _ _ s t hd he hs ht
  let u (k : I × J) := S.val ![s k.1,t k.2]
  have hu : (bipro.lift u).Monic := by
    intro x y e
    rw [bipro.lift_apply,bipro.lift_apply,bipro.tuple_inj] at e
    apply S.read_injective
    have h₁ j : (fun z => S.read x ![z,t j]) = fun z => S.read y ![z,t j] :=
      Perfect.ext ha hd hs (row _ (S.read_mem _) _) (row _ (S.read_mem _) _)
        (fun i => congrFun e (i,j))
    funext z
    have hz : z = ![z 0,z 1] := by funext i; fin_cases i <;> rfl
    rw [hz]
    exact congrFun (Perfect.ext hc he ht (col _ (S.read_mem x) (z 0))
      (col _ (S.read_mem y) (z 0)) (fun j => congrFun (h₁ j) (z 0))) (z 1)
  have di : (Fintype.card I : ℝ) = d := by exact_mod_cast hd.symm
  have dj : (Fintype.card J : ℝ) = d := by exact_mod_cast he.symm
  apply (lift_iso u).mp
  rw [(len_faithful C).isIso_iff, (len C).rk_monic hu, and_iff_right rfl]
  simpa [Tape.mass,Length.apply_bipro,di,dj,diag₂,det_fin_two] using hm

variable [Fintype Λ] [UnaryLaws] [PhaseLaws]
variable {X : Λ → C} {A : ∀ l, Curves n (X l)}

theorem System.saturated (h : System T A) {L B} (hb : Suitable T L B) :
    ∃ S : ∀ l, Tape Square (X l),
      (∀ l, Section (A l) L (shifted T L B l) (S l)) ∧
      (∀ l, (S l).mass = ((shifted T L B l).det : ℝ) * len C (X l)) := by
  obtain ⟨S,hs,he⟩ := h.surface hb
  rw [← h.moment hb] at he
  have hi l (_ : l ∈ Finset.univ) : (S l).mass ≤ ((shifted T L B l).det : ℝ) * len C (X l) :=
    mass_upper (h.high l) (hs l) (shifted_symm (h.symm l) hb.symm) (hb.each l)
      (fun _ hp _ => hb.wide l hp)
  exact ⟨S,hs,fun l => (Finset.sum_eq_sum_iff_of_le hi).mp
    (le_antisymm (Finset.sum_le_sum hi) he) l (Finset.mem_univ _)⟩

theorem System.full (h : System T A) (l) : Full (wide T l) (A l) := by
  intro p q hp hq
  obtain ⟨L,B,d,hb,hd,hr,hb'⟩ := suitable_diag h.symm l hp hq
  obtain ⟨S,hs,hm⟩ := h.saturated hb
  specialize hs l
  specialize hm l
  rw [hd] at hs hm
  have hpw : wide T l p d := by simpa only [hd,hr,deg_rd] using hb.wide l r_ne
  have hqw : wide T l q d := by simpa only [hd,hb',deg_bd] using hb.wide l b_ne
  refine ⟨d,d,hpw,hqw,fun _ => ?_,S l,diag_surface hs hp hq hr hb' hm
    ((h.high l).perfect hp hpw 0) ((h.high l).perfect hq hqw 0)⟩
  simpa only [hd,mulVec_add,hr,hb',deg_rbd] using hb.wide l rb_ne

theorem saturation : Saturation where
  upper h _ _ _ hs hb hp hw := mass_upper h hs hb hp hw
  full := System.full

end Marker

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
