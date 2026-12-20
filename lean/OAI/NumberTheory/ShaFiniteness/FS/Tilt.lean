module

public import OAI.NumberTheory.ShaFiniteness.FS.Board

/-!
# Tilting by local powers

An auxiliary lattice modification. Uniform signed cost across
an arbitrary finite set of horizontal places. In particular, a
fiber over a prime, or a singleton.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s t : Stamp}

namespace Script
variable (D)

def fiber (q : Nat.Primes) : Finset (FinPlace D.K) :=
  Finset.univ.map ⟨fun e : FinEmb D.K q => ⟨q,e⟩, fun _ _ h => by injection h⟩

@[simp] theorem mem_fiber (q u) : u ∈ D.fiber q ↔ u.1 = q := by
  rw [fiber, Finset.mem_map]
  constructor
  · rintro ⟨_,_,rfl⟩; rfl
  · rcases u with ⟨r,e⟩; change r = q → _
    rintro rfl; exact ⟨e, Finset.mem_univ _, rfl⟩

theorem sum_fiber (q) (f : FinPlace D.K → ℝ) :
    ∑ u ∈ D.fiber q, f u = ∑ e, f ⟨q,e⟩ := Finset.sum_map ..

@[simp] theorem sum_fiber_wt (q) : ∑ u ∈ D.fiber q, D.wt u = 1 :=
  (D.sum_fiber ..).trans (D.sum_wt _)

theorem eventually_fst_ne (q) :
    ∀ᶠ u : FinPlace D.K in Filter.cofinite, u.1 ≠ q := by
  have h : ∀ᶠ u in Filter.cofinite, u ∉ D.fiber q := by
    generalize D.fiber q = F; simp
  simpa using h

end Script

open Filter

namespace Board
variable (P : Board D W s) (w : ℝ) (F : Finset (FinPlace D.K)) (d : ℝ)

open Classical in
def tiltBases : P.Bases :=
  fun u => if u ∈ F then P.shift u d (P.base u) else P.base u


theorem tiltBases_fin : ∀ᶠ u in cofinite, P.tiltBases F d u = P.base u := by
  have h : ∀ᶠ u in cofinite, u ∉ F := by simp
  exact h.mono fun u hu => by simp [tiltBases,hu]

abbrev tilt : W.Bundle := (P.can w).modify (P.tiltBases F d) (P.tiltBases_fin F d)

theorem deg_tilt (X : P.obj.Cut) :
    (P.tilt w F d).deg X = (P.can w).deg X +
      ↑(∑ u ∈ F, D.wt u * (P.red u X).idx (P.shift u d (P.base u)) (P.base u)) := by
  unfold tilt
  rw [Bundle.deg_modify_sum (P.can w) (P.tiltBases F d) _ F (fun u hu => ite_eq_right hu)]
  congr 2
  exact Finset.sum_congr rfl fun u hu => by rw [tiltBases, ite_eq_left hu]; rfl

variable {X : P.obj.Cut}

theorem deg_tilt_stable (h : P.Stable X) :
    (P.tilt w F d).deg X = (P.can w).deg X +
      ↑(-d * (∑ u ∈ F, D.wt u * P.rate u X)) := by
  rw [P.deg_tilt]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Sub.idx_comm, P.idx_shift u h]
  ring

theorem price_tilt (hx : (P.can w).Good X) :
    (P.tilt w F d).price X = (P.can w).price X +
      ∑ u ∈ F, D.wt u * (P.red u X).idx (P.shift u d (P.base u)) (P.base u) := by
  apply Bundle.price_eq
  rw [P.deg_tilt, hx.price, WithBot.coe_add]


variable (Q : Board D W t)

/-- Power-intertwining on the cold slot. -/
def Inter (f : P.obj ⟶ₒ Q.obj) : Prop :=
  ∀ q d, f.comp (P.vert (D.pow q d)) = (Q.vert (D.pow q d)).comp f

namespace Inter

variable {P Q w} {w' : ℝ} {f : P.obj ⟶ₒ Q.obj}
  {Y : Q.obj.Cut} {u : FinPlace D.K} {g : P.loc u ⟶ₜ Q.loc u}

omit [W.Sound] in
theorem map (hi : P.Inter Q f) (hx : P.Stable X) : Q.Stable (f.map X) :=
  fun q d => by
    rw [Stage.Obj.Hom.Stable, ← Stage.Obj.Hom.comp_map, ← hi, Stage.Obj.Hom.comp_map]
    exact f.map_mono (hx q d)

omit [W.Sound] in
theorem comap (hi : P.Inter Q f) (hy : Q.Stable Y) : P.Stable (f.comap Y) :=
  fun q d => by
    rw [Stage.Obj.Hom.Stable, ← f.gc, ← Stage.Obj.Hom.comp_map, hi,
        Stage.Obj.Hom.comp_map, Stage.Obj.Hom.map_comap]
    exact ((Q.vert _).map_mono inf_le_right).trans (hy q d)

theorem hot_comm (hi : P.Inter Q f)
    (hg : (P.can w).Sync (Q.can w') f u g) (x) :
    g.comp (P.power u x) = (Q.power u x).comp g := by
  apply (hg.comp (P.sync_power u w w x)).unique
  rw [hi]
  exact (Q.sync_power u w' w' x).comp hg


variable {F d}

theorem sends_shift (hi : P.Inter Q f)
    (hg : (P.can w).Sync (Q.can w') f u g) {L K} (hs : g.Sends L K) (x) :
    g.Sends (P.shift u x L) (Q.shift u x K) := by
  intro y hy
  rw [P.mem_shift] at hy
  rw [Q.mem_shift, ← Hom.comp_apply, ← hi.hot_comm hg, Hom.comp_apply]
  exact hs hy

theorem fee_tilt {k} (hi : P.Inter Q f)
    (hs : ∀ u ∈ F, ∃ g, (P.can w).Spec (Q.can w') f u g) :
    (P.tilt w F d).Fee (Q.tilt w' F d) f k ↔ (P.can w).Fee (Q.can w') f k := by
  unfold tilt
  rw [Bundle.fee_modify_iff]
  intro u
  by_cases hu : u ∈ F
  · obtain ⟨g,hg⟩ := hs u hu
    rw [tiltBases, tiltBases, ite_eq_left hu, ite_eq_left hu]
    exact Or.inr ⟨_, hg, hi.sends_shift hg.sync hg.sends d⟩
  · exact Or.inl ⟨ite_eq_right hu, ite_eq_right hu⟩

private theorem coeff {a b c : ℝ} (h : ∀ d, d*(a-b) ≤ c) : a = b := by
  by_contra hab
  obtain ⟨t,ht⟩ := exists_gt c
  exact ht.not_ge (by simpa [div_mul_cancel₀ _ (sub_ne_zero.mpr hab)] using h (t/(a-b)))


/-- Rates grade additively at a place of specialization. -/
theorem rate_grade (hi : P.Inter Q f)
    (hr : (P.can w).Rational (Q.can w') f)
    (hg : (P.can w).Spec (Q.can w') f u g)
    (hX : P.Stable X) (hY : Q.Stable Y)
    (hx : (P.can w).Good X) (hy : (Q.can w').Good Y) :
    P.rate u X + Q.rate u Y =
      P.rate u (X ⊓ f.comap Y) + Q.rate u (f.map X ⊔ Y) := by
  classical
  obtain ⟨hk,hj⟩ := hr.grade hx hy
  obtain ⟨k,hf⟩ := hr
  apply mul_left_cancel₀ (D.wt_pos u).ne'
  apply coeff (c := ((P.can w).price (X ⊓ f.comap Y) +
    (Q.can w').price (f.map X ⊔ Y) + k) - ((P.can w).price X + (Q.can w').price Y))
  intro d
  have h := ((hi.fee_tilt (w:=w) (w':=w') (F := {u}) (d := -d)
    (by simp only [Finset.mem_singleton, forall_eq]; exact ⟨_,hg⟩)).mpr hf).grade X Y
  rw [P.deg_tilt_stable _ _ _ hX, Q.deg_tilt_stable _ _ _ hY,
    P.deg_tilt_stable _ _ _ (hX.inf (hi.comap hY)),
    Q.deg_tilt_stable _ _ _ ((hi.map hX).sup hY),
    hx.price,hy.price,hk.price,hj.price] at h
  simp only [Finset.sum_singleton, neg_neg, ← WithBot.coe_add, WithBot.coe_le_coe] at h
  linarith only [h]

end Inter
end Board
end OAI.NumberTheory.ShaFiniteness
