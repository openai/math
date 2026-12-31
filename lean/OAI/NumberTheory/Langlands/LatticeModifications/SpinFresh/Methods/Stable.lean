module

public import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Methods.Staves
import OAI.NumberTheory.Langlands.RotorRank
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Order.Filter.Map
import Mathlib.Tactic.Linarith

/-!
# Pencil certification of a win in stacked contexts

A `Match` entry is certified by a filter of pencils `p` (battery rank
positive). The **normalized cost** of the leading term agrees with
that of the competitor. But evaluation at every natural number costs,
asymptotically, no more than the would-be winner.

* Rotor: intercept is a peeled multiplier. The plateau Hall
  rectangle keeps pencil evaluations cheap!
* Stack: add pencils. Each estimate works because certification
  holds in every affine context (so put one of the summands into
  the context). Make choices successively.

Finally `Dwell` will extract the win by semicontinuity and grading.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh

open scoped Ac
open SemiAct SemiAct.ProofTint Filter

namespace Methods

variable {N C : Ac} [Tensor N] [Abel C]
variable (S : SemiAct C N) (r : N → ℝ) (ℓ : Length C ℝ) {Y P : N}

@[expose] public def Certified (v u : Spigot Y) : Prop :=
  ∃ L : Filter (Pen Y), L.NeBot ∧
    ∀ (c d : Context S Y) (n : ℕ) {ε : ℝ}, 0 < ε → ∀ᶠ p in L,
      0 < r p.lead.carrier ∧
      d.cost ℓ p.lead = d.cost ℓ u * r p.lead.carrier ∧
      c.cost ℓ (p.pt n) ≤ (c.cost ℓ v + ε) * r p.lead.carrier

variable {S r ℓ} {v u v' u' : Spigot Y}

theorem Certified.post (h : Certified S r ℓ v u) (e : Mor Y P) :
    Certified S r ℓ (v.post e) (u.post e) := by
  obtain ⟨L,_,h⟩ := h
  refine ⟨L.map (·.post e),inferInstance,fun c d n _ he => eventually_map.mpr ?_⟩
  refine (h (c.pre e) (d.pre e) n he).mono fun p hp => ?_
  rw [Pen.pt_post]
  dsimp only [Pen.post]
  rw [c.cost_pre,c.cost_pre,d.cost_pre,d.cost_pre]
  exact hp

private lemma wrap {a b c x y ε : ℝ} (pos : 0 < y)
    (i : b ≤ (a + ε/2)*x) (j : c ≤ (b + (ε/2)*x)*y) :
    c ≤ (a + ε)*(x*y) := by
  linarith only [mul_le_mul_of_nonneg_right i pos.le,j]

variable (spec : S.RotorSpec r ℓ)
include spec

theorem Certified.plus
    (h : Certified S r ℓ v u) (k : Certified S r ℓ v' u') :
    Certified S r ℓ (v.plus v') (u.plus u') := by
  obtain ⟨L,_,h⟩ := h
  obtain ⟨M,_,k⟩ := k
  refine ⟨L.bind (fun p => M.map p.plus),alive,?_⟩
  intro c d n ε he
  refine eventually_bind.mpr ?_
  filter_upwards [h (c.plus v') (d.plus u') n (half_pos he)] with p hp
  refine eventually_map.mpr ?_
  filter_upwards [k (c.plus (p.pt n)) (d.plus p.lead) n (mul_pos (half_pos he) hp.1)] with q hq
  have t : r (p.plus q).lead.carrier = r p.lead.carrier * r q.lead.carrier :=
    spec.rank.tensor _ _
  rw [t]
  refine ⟨mul_pos hp.1 hq.1,?_,?_⟩
  · change d.cost ℓ (p.lead.plus q.lead) = _
    rw [d.cost_plus spec,hq.2.1,← d.cost_plus spec,d.cost_left spec,hp.2.1,
      ← d.cost_left spec,mul_assoc]
  · apply wrap hq.1 (b := c.cost ℓ ((p.pt n).plus v'))
    · rw [c.cost_left spec,c.cost_left spec]
      exact hp.2.2
    · rw [Pen.pt_plus,c.cost_plus spec,c.cost_plus spec]
      exact hq.2.2

omit spec in
private lemma fuse {X Z : C} {U : Sb X} {V : Sb Z}
    {a b : Mor X Z} (ha : a.push U ≤ V) (hb : b.push U ≤ V) :
    (a + b).push U ≤ V := by
  rintro _ ⟨x,hx,rfl⟩
  rw [Mor.add_apply]
  exact V.add_mem (ha ⟨_,hx,rfl⟩) (hb ⟨_,hx,rfl⟩)

theorem Certified.rotor (hv : v.Rotor r) (hu : r u.carrier = 1) :
    Certified S r ℓ v u := by
  obtain ⟨L,_,h⟩ := frequentHall spec hv
  refine ⟨L.map (Pen.slide · u),inferInstance,?_⟩
  intro c d n ε he
  refine eventually_map.mpr ?_
  filter_upwards [h c.a c.f he] with w hw
  obtain ⟨U,V,pos,hit,gate,low⟩ := hw
  have rank : r (Pen.slide w u).lead.carrier = r w.carrier :=
    (spec.rank.tensor _ _).trans (by rw [hu,mul_one])
  rw [rank]
  refine ⟨pos,d.cost_slide spec w u,?_⟩
  rw [Pen.pt_slide,c.cost_plus spec]
  refine le_trans ?_ low
  let G := u.carrier
  have t : (S.map (B S c.a c.f w) (aid G)).push ((S.right G).sub U) ≤
      (S.right G).sub V := by
    have p := (S.right G).sub_mono gate
    rwa [(spec.right_exact G).sub_push] at p
  refine (ℓ.rk_le_gate (fuse t (hit.insert (n • u.val)))).trans ?_
  rw [spec.len _ G,spec.sb_sub,spec.sb_sub,hu,mul_one,mul_one,mul_one]

public theorem certify (h : Match r v u) : Certified S r ℓ v u := by
  induction h with
  | rotor v u => exact Certified.rotor spec v u
  | post _ e ih => exact ih.post e
  | plus _ _ a b => exact a.plus spec b

end Methods
end OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh
