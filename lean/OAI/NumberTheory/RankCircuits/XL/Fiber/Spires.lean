module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Grooves

/-!
# Sail indexing

Global sails indexed by Gq elements (their first columns' lines).
In particular the spin action is transitive. The key fact: mast is
the unique sail fixed by a standard upper unipotent, and hence motions
upper-triangular at q stay on mast; this uses the precise panel
analysis.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Auto.GL2

namespace Sail

variable (s : Sail q)

lemma push_one : s.push (one_mem _) = s := Sail.ext (slide_one _)

lemma push_mul {a b} (g : a ∈ harbor q) (h : b ∈ harbor q) :
    s.push (mul_mem g h) = (s.push h).push g :=
  Sail.ext (slide_mul ..)

lemma push_pull {a} (g : a ∈ harbor q) :
    (s.push (inv_mem g)).push g = s :=
  Sail.ext (slide_slide_inv ..)

lemma pull_push {a} (g : a ∈ harbor q) :
    (s.push g).push (inv_mem g) = s :=
  Sail.ext (slide_inv_slide ..)

end Sail

namespace Mast

variable [FiberAPI]

lemma unique (s : Sail q) (e : s.push (helm_harbor (Reel.upper 1)) = s) :
    s = mast q := by
  ext x
  obtain ⟨A,h⟩ := Page.cover q x
  obtain ⟨B,a,b⟩ := exists_ge_ge A (Page.first q (2*A.n))
  obtain ⟨g,l⟩ := B.whirling s
  let C := Page.first q (2*A.n)
  let u := Reel.upper (q := q) 1
  have hline : line C.n (u*g).1 = line C.n g.1 := by
    apply C.panel_line
    refine (C.same ..).mpr fun y k => ?_
    have z := Page.mono b k
    have t := B.staysF _ (inv_mem (helm_mem u)) z
    rw [← push_whirl,Sail.push_w,← l t,← l z]
    exact congrArg (fun s : Sail q => s.w y) e
  have gu : line A.n g.1 = line A.n 1 :=
    line_eq_one.mpr (fixed_upper_line (Reel.det g) hline)
  rw [l (Page.mono a h),
    (A.same ..).mp ((A.line_panel g 1).mp gu) h,whirl_one]

omit [FiberAPI] in
private lemma weave {g : Gq q} (h : g.c = 0) :
    ∃ z, SemiconjBy g (upper z) (upper 1) := by
  obtain ⟨z,e⟩ := (units_of_c_zero g h).1.dvd (a := g.d)
  exact ⟨z,by unfold SemiconjBy; ext <;> simp [h,← e, add_comm]⟩

lemma pinned {a} (g : a ∈ harbor q) (h : (evG q a.ga).c = 0) :
    (mast q).push g = mast q := by
  let b := helm (Reel.upper (q := q) 1)
  obtain ⟨z,e⟩ := weave h
  have w : (a⁻¹*b*a).ga = hereG q (upper z) := by
    have r : b.ga = hereG q (upper 1) := by rw [upper_helm]; simp
    rw [Duo.mul_ga,Duo.mul_ga,Duo.inv_ga,r,mul_assoc,← (semiconj_hereG q e).eq,
      inv_mul_cancel_left]
  have k : (a⁻¹*b*a).base = 1 := by simp [b,helm_base]
  apply unique
  ext x
  rw [Sail.push_w,Sail.push_w,Sail.push_w]
  have y := gauss_upper (reduces q).nonarch w k (a⁻¹ • b⁻¹ • x)
  rw [← glow_eq,mul_smul,smul_inv_smul,mul_smul,smul_inv_smul] at y
  exact y.symm

end Mast

lemma ev_helm (g : Reel q) : evG q (helm g).ga = kin q g.1 := by
  rw [helm_ga, ← hereG_kin, evG_hereG]

open Glacier (Agree)

lemma chart_gust (x : Gq q) :
    ∃ a ∈ harbor q, Agree (evG q a.ga) x :=
  let ⟨k,d,h⟩ := Glacier.kin_cover x
  ⟨_, helm_harbor ⟨k,d⟩, by rw [ev_helm]; exact h⟩

/-- Global sail with given index (read on first column). -/
def pennon (x : Gq q) : Sail q :=
  (mast q).push (chart_gust x).choose_spec.1

variable {x y z : Gq q}

lemma agree_trans (h : Agree x y) (k : Agree y z) : Agree x z := by
  unfold Agree at *
  rw [← mul_inv_cancel_left y z,← mul_assoc,mul_c,h,k,zero_mul,mul_zero,add_zero]

variable [FiberAPI]

lemma pennon_gust {a} (g : a ∈ harbor q) (h : Agree (evG q a.ga) x) :
    pennon x = (mast q).push g := by
  have k := (chart_gust x).choose_spec
  unfold pennon
  rw [← Sail.push_pull ((mast q).push k.1) g, ← Sail.push_mul _ (inv_mem g) k.1,
    Mast.pinned (mul_mem (inv_mem g) k.1) (by
      rw [Duo.mul_ga,Duo.inv_ga,map_mul,map_inv]
      exact agree_trans h k.2.symm)]

lemma pennon_eq (h : Agree x y) : pennon x = pennon y :=
  let k := (chart_gust y).choose_spec
  pennon_gust k.1 (agree_trans k.2 h.symm)

lemma push_pennon {a} (g : a ∈ harbor q) (x) :
    (pennon x).push g = pennon (evG q a.ga * x) := by
  obtain ⟨b,k,h⟩ := chart_gust x
  rw [pennon_gust k h, ← Sail.push_mul]
  exact (pennon_gust _ (by
    rw [Duo.mul_ga,map_mul, Agree,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact h)).symm

lemma pennon_cover (s : Sail q) : ∃ x, pennon x = s :=
  let ⟨_,g,e⟩ := s.gust
  ⟨_,(pennon_gust g (.refl _)).trans (Sail.ext e)⟩

lemma whirl_cover (s : Sail q) : ∃ g, whirl g = s := by
  obtain ⟨x,rfl⟩ := pennon_cover s
  obtain ⟨k,d,e⟩ := Glacier.kin_cover x
  exact ⟨⟨k,d⟩,(pennon_gust (helm_harbor ⟨k,d⟩) (by rw [ev_helm]; exact e)).symm⟩

lemma push_same {a} (g : a ∈ harbor q) (e : evG q a.ga = 1) (s : Sail q) :
    s.push g = s :=
  let ⟨_,h⟩ := pennon_cover s
  by rw [← h,push_pennon,e,one_mul]

end OAI.NumberTheory.RankCircuits.XL.Fiber
