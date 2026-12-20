module

public import OAI.NumberTheory.ShaAV.PV.ProdMap
public import OAI.NumberTheory.ShaAV.Projectivize.FracAt
public import OAI.NumberTheory.ShaAV.Projectivize.Box

/-!
# Criterion for regularity of projective maps

Given a generic filter on the source, we look for projective formulas at
each point that agree with the map there and generically. They will then
satisfy the cross multiplication identities everywhere, and hence they give
regularity.
-/

@[expose] public section

namespace SAV.Projectivize

open Filter
open MvPolynomial hiding X

lemma Cross.smul {I : Type} {u v : I → ℂ} (h : Cross u v) (s : ℂ) :
    Cross u (s • v) := by
  intro i j
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, h, mul_left_comm]

lemma Cross.refl {I : Type} (u : I → ℂ) : Cross u u :=
  fun _ _ => mul_comm ..

lemma Cross.exists_smul {I : Type} {u v : I → ℂ} (h : Cross u v) (hu : u ≠ 0) :
    ∃ c : ℂ, v = c • u := by
  obtain ⟨c, e⟩ := h.scale hu
  exact ⟨c, funext fun i => (e i).trans (mul_comm ..)⟩

variable {X Y : PV}

lemma pv_eval {x : X} {I : Type} {c : X → I → ℂ}
    (hc : ∀ i, X.RegAt x (fun y => c y i)) (p : MvPolynomial I ℂ) :
    X.RegAt x (poly c p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show poly c (C a) = fun _ => a from funext fun _ => eval_C _]
    exact .const _
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, show poly c (MvPolynomial.X i) = fun y => c y i from funext fun _ => eval_X _]
    exact hp.mul (hc i)

private lemma common {x : X} {I : Type} {f : I → X → ℂ}
    (hf : ∀ i, X.RegAt x (f i)) (s : Finset I) :
    ∃ d, ∃ g ∈ X.forms d, g x ≠ 0 ∧ ∀ i ∈ s, g * f i ∈ X.forms d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, _, X.one_mem, one_ne_zero, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨d, g, hg, hgx, he⟩ := ih
    obtain ⟨e, h, hh, hhx, hhi⟩ := hf i
    refine ⟨_, _, X.mul_mem hg hh, mul_ne_zero hgx hhx, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [mul_assoc]
      exact X.mul_mem hg hhi
    · rw [mul_right_comm]
      exact X.mul_mem (he j hj) hh

/-- Formula correct at the point and in the filter. -/
def Formula (f : X → Y) (x : X) (l : Filter X) : Prop :=
  ∃ (d : ℕ) (p : X → Y.ι → ℂ), (∀ i, (fun y => p y i) ∈ X.forms d) ∧
    p x ≠ 0 ∧ Cross (Y.coord (f x)) (p x) ∧
    ∀ᶠ y in l, Cross (Y.coord (f y)) (p y)

variable {f : X → Y} {l : Filter X}

lemma formula_of_frac {x : X} {I : Type} {c : X → I → ℂ}
    (hc : ∀ i, X.RegAt x (fun y => c y i))
    {v : X → Y.ι → ℂ} (hne : v x ≠ 0)
    (hv : ∀ᶠ y in pure x ⊔ l, Cross (Y.coord (f y)) (v y))
    (hf : ∀ i, FracAt (poly c) x (pure x ⊔ l) (fun y => v y i)) :
    Formula f x l := by
  obtain ⟨p, q, hq, he⟩ := FracAt.clear hf
  obtain ⟨d, g, -, hgx, hg⟩ := common (fun i => pv_eval hc (p i)) Finset.univ
  let w (y : X) i := g y * poly c (p i) y
  have hw : ∀ᶠ y in pure x ⊔ l, w y = (g y * poly c q y) • v y := by
    filter_upwards [he] with y hy
    exact funext fun i => by
      simp only [w, Pi.smul_apply, smul_eq_mul, mul_assoc, hy i]
  have h : ∀ᶠ y in pure x ⊔ l, Cross (Y.coord (f y)) (w y) := by
    filter_upwards [hv, hw] with y h e
    exact e.symm ▸ h.smul _
  rw [eventually_sup, eventually_pure] at hw h
  refine ⟨d, w, fun i => hg i (Finset.mem_univ i), ?_, h⟩
  rw [hw.1]
  exact smul_ne_zero (mul_ne_zero hgx hq) hne

lemma reg_of_formula [l.NeBot] (hl : ∀ x, l ≤ X.nhds x)
    (h : ∀ x, Formula f x l) : X.Reg Y f := by
  intro x
  obtain ⟨d, p, hp, hpx, -, hep⟩ := h x
  have all (y : X) : Cross (Y.coord (f y)) (p y) := by
    obtain ⟨e, q, hq, hqy, hy, heq⟩ := h y
    refine hy.trans ?_ hqy
    intro i j
    by_contra hn
    have hm := Submodule.sub_mem _ (X.mul_mem (hq i) (hp j)) (X.mul_mem (hq j) (hp i))
    have he := (X.eventually_ne_zero hm (sub_ne_zero.mpr hn)).filter_mono (hl y)
    obtain ⟨z, hz, hpz, hqz⟩ := (he.and (hep.and heq)).exists
    exact hz (sub_eq_zero.mpr (hqz.symm.trans hpz (Y.normalized _).ne_zero i j))
  choose g hg using fun y => (all y).exists_smul (Y.normalized _).ne_zero
  refine ⟨d, g, fun e => hpx (by rw [hg, e, zero_smul]), fun i => ?_⟩
  have he : g * (Y.var i ∘ f) = fun y => p y i :=
    funext fun y => (congrFun (hg y) i).symm
  rw [he]
  exact hp i

lemma curry_nhds {m : Filter Y} (hl : ∀ x, l ≤ X.nhds x) (hm : ∀ y, m ≤ Y.nhds y)
    (z : X.prod Y) : l.curry m ≤ (X.prod Y).nhds z := by
  letI := (X.prod Y).top
  intro s hs
  have hs' : ∀ᶠ w in (X.prod Y).nhds z, s ∈ (X.prod Y).nhds w :=
    eventually_eventually_nhds.mpr hs
  have hr := ((PV.Reg.id X).pair (PV.Reg.const X Y z.2)).tendsto z.1
  refine eventually_curry_iff.mpr (hl z.1 ?_)
  refine (hr.eventually hs').mono fun x hx => hm z.2 ?_
  exact ((PV.Reg.const Y X x).pair (PV.Reg.id Y)).tendsto z.2 hx

end SAV.Projectivize
