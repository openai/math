module
public import OAI.NumberTheory.RankCircuits.Crystal.Bubbles
public import OAI.NumberTheory.RankCircuits.Crystal.Frost
public import OAI.NumberTheory.RankCircuits.EC.HaloJob

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

open Series Sheet Multiset
local notation "G" => Grid J.d

open scoped SumMist

/-- Halo based at any outer pole. Argument order matches univariate arrays. -/
def lamp (a : r.page.Pole) (y : Pt) (x : G) := E.T.halo x a.val y

lemma lamp_up (a : r.page.Pole) (y : Z) :
    ∃ F, E.T.Sec 1 (J.d • y + a.u) F ∧
      ∀ x : G, ∀ z, pr z = x.val →
        F z = r.lamp a (pr y) x * E.T.psi a.u z := by
  refine ⟨_,(E.T.sec_psi _).div_const
    (E.T.sigma (J.d • y + a.u) / E.T.sigma a.u), fun x z hz => ?_⟩
  have ne : E.T.psi a.u z ≠ 0 := by
    rw [Ne,Theta.psi_eq_zero,hz,Pole.pr_u]
    exact a.avoids x
  rw [lamp,← a.pr_u,E.T.halo_eq hz,Theta.beam]
  rw [div_right_comm,div_mul_cancel₀ _ ne]

lemma lamp_shift (a : r.page.Pole) (y : Z) (g : G) :
    ∃ H, E.T.Sec 1 (J.d • y + (a.shift g).u) H ∧
      ∀ x : G, H x.val.up =
        r.lamp a (pr y) (x+g) * E.T.psi (a.shift g).u x.val.up := by
  obtain ⟨F,s,e⟩ := r.lamp_up a y
  let w := (a.shift g).u - a.u
  have u : a.u + w = (a.shift g).u := by simp [w]
  refine ⟨_,((s.translate w).div_const (phase a.u w)).adjust rfl
    (by rw [one_smul,add_assoc,u]), fun x => ?_⟩
  rw [e (x+g) _ (by simp [w]),one_smul,mul_assoc,E.T.psi_add,u,
    ← mul_assoc, mul_div_cancel_right₀ _ (Bichar.ne_zero _ _ _)]

lemma lamp_bubbly (a : r.page.Pole) {y : Pt} (h : r.Deep y) (x : G) :
    r.Bubbly (r.lamp a y x) := by
  have d0 : ρ a.val = 1 := by simpa using r.dry_add a 0
  have hx := r.dry_add a x
  have e := E.halo_difference _ r.slack x d0 hx h.small 1 0
  simp [fwdDiff,E.T.halo_zero x (r.dry_ne d0) (a.avoids x)] at e
  unfold Bubbly lamp
  unfold Deep at h
  misty [e,h]

lemma lamp_prod (a : r.page.Pole) {y : Pt} (h : r.Deep y) (g : G) :
    Mild {a,a.shift g} (fun x => r.lamp a y (x+g) * r.lamp a (-y) x) := by
  refine ⟨?_,fun x => ((r.lamp_bubbly a h (x+g)).mul
    (r.lamp_bubbly a h.neg x)).tight.down⟩
  obtain ⟨y,rfl⟩ := pr_surjective y
  obtain ⟨F,s,e⟩ := r.lamp_shift a y g
  obtain ⟨H,t,f⟩ := r.lamp_up a (-y)
  refine ⟨_, (s.mul t).adjust (by simp)
    (by rw [smul_neg]; simp; abel), fun x => ?_⟩
  rw [e,f x _ (pr_up _),map_neg]
  simp
  ring

lemma lamp_small {U n : ℕ} (s : r.Span U) (hn : n ≤ U^2)
    (a : r.page.Pole) {y : Pt} (h : r.Deep y) :
    (r.soft n).Fr (U^10) (r.lamp a y) := by
  refine (foam_collect (n:=n) (a:=a) (d:=2)
    (r.lamp_bubbly a h) (r.lamp_bubbly a h.neg)
    (by decide) (by spade [s,hn]) ?_ ?_).inflate (by spade [s,hn])
  · intro g
    refine At.soft (At.inflate (d:=1) ?_ (by decide))
    change Mild (1 • _) _
    rw [one_smul]
    exact r.lamp_prod a h g
  · refine At.soft ?_
    change Mild (replicate 2 a) _
    have e : a.shift 0 = a := Pole.ext (by simp)
    simpa [e] using r.lamp_prod a h 0

end Rain
end OAI.NumberTheory.RankCircuits.Crystal
