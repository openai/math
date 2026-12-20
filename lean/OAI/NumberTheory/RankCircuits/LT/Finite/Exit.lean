module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Paired
public import OAI.NumberTheory.RankCircuits.LT.Finite.Law

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

lemma oe_dye : (v.dye (RingHom.id _) 1).Within {x | ‖x‖ = 1} := by
  simp only [dye, stamp_one]
  refine ((sub_within _).push _).mono ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (mem_ballG.mp hx).2.2.2.2

private lemma far_brass (m k n : ℕ) (hm : 0 < m) (le : n ≤ m)
    (x y : v.F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (p.val : ℝ)^n * ‖(v.brass m k (x,y)).2‖ ≤ ‖(v.brass m k (x,y)).1‖^2 := by
  let a := (p.val : v.F)^k * (p.val : v.F)^m * x
  let b := (p.val : v.F)^k * y
  have na : ‖a‖ = ‖(p.val : v.F)‖^k * ‖(p.val : v.F)‖^m := by simp [a,hx]
  have nb : ‖b‖ = ‖(p.val : v.F)‖^k := by simp [b,hy]
  have lt : ‖a‖ < ‖b‖ := by
    rw [na,nb]
    exact mul_lt_of_lt_one_right (pow_pos v.norm_p_pos _)
      (pow_lt_one₀ v.norm_p_pos.le v.norm_p_lt_one hm.ne')
  have ge : ‖b‖ ≤ ‖a+b‖ := by
    have := IsUltrametricDist.norm_add_le_max (-a) (a+b)
    rw [neg_add_cancel_left, norm_neg, le_max_iff] at this
    exact this.resolve_left lt.not_ge
  change _ * ‖a * b‖ ≤ ‖a+b‖^2
  have lp : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ lp.le le) (norm_nonneg _)).trans
    (le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) ge 2))
  rw [norm_mul, sq, ← mul_assoc, na, nb, mul_comm (_^k) (_^m), ← mul_assoc,
    norm_p, inv_pow, mul_inv_cancel₀ (pow_pos (one_pos.trans lp) _).ne', one_mul]

lemma far_traceDet (m k n : ℕ) (hm : 0 < m) (le : n ≤ m) :
    ((v.sprint m k).push traceDet).Within {z | (p.val : ℝ)^n * ‖z.2‖ ≤ ‖z.1‖^2} := by
  rw [v.sprint_plain m k hm]
  apply ((v.oe_dye.prod v.oe_dye).push _).mono
  rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  exact v.far_brass m k n hm le x y hx hy

lemma closed_far (n) : IsClosed {z | v.Far n z} :=
  isClosed_le (by fun_prop) (by fun_prop)

lemma sprint_escape {X : Type*} [TopologicalSpace X] [T4Space X]
    {p : GL2 (Ade K) → X} (cp : Continuous p)
    {s : Set X} (hs : IsClosed s) {m k : ℕ}
    (u : ((v.liftSprint m k).push p).Within s) :
    (v.liftSprint m k).Within {g | Rooted {v.place} g ∧ p g ∈ s} := by
  rw [liftSprint, push_push _ v.place.continuous_postG cp] at u
  apply (((v.sprint_bright m k).reflect (by fun_prop) hs u).push _).mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨fun z hz => Place.readG_postG_of_ne hz _,hx⟩

end Spot

namespace Flight
open GL2 Amp

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) {p : Nat.Primes} (good : Good L p)
    {v : Spot K (some p)} {w : Spot L (some p)}
    (h : w.under t.i = v) (hs : ¬ t.Split v)

include h hs

private lemma sprint_down (m k n : ℕ) (hm : 0 < m) (le : n ≤ m) :
    ((v.liftSprint m k).push t.castDown).Within {z | w.Far n z} := by
  rw [Spot.liftSprint, push_push _ v.place.continuous_postG t.continuous_castDown]
  let f (x : v.F × v.F) :=
    w.place.plate (Prod.map (Spot.map t.i h) (Spot.map t.i h) x)
  have eq (x) : t.castDown (v.place.postG x) = f (traceDet x) :=
    (t.castDown_post h hs x).trans (congrArg _ (traceDet_map ..))
  simp_rw [eq]
  rw [← push_push _ continuous_traceDet (show Continuous f by unfold f; fun_prop)]
  apply ((v.far_traceDet m k n hm le).push _).mono
  rintro _ ⟨⟨a,b⟩,hx,rfl⟩
  simpa [Spot.Far,f,Place.plate] using hx

lemma escape_down (n : ℕ) (hn : 0 < n) :
    (v.CI t.d n).Within {g | Rooted {v.place} g ∧ w.Far n (t.castDown g)} := by
  have u (m k) (le : n ≤ m) := v.sprint_escape t.continuous_castDown (w.closed_far n)
    (t.sprint_down h hs m k n (hn.trans_le le) le)
  rw [Spot.CI_lift]
  have a (m) : m ≤ t.d * m := Nat.le_mul_of_pos_left _ t.prime.pos
  exact ((u _ _ ((Nat.le_add_right n 2).trans (a _))).smul _).sub
    ((u _ _ (a _)).smul _)

include good

lemma escape_up (n : ℕ) (hn : 0 < n) :
    (w.CI 1 n).Within {g | Rooted {w.place} g ∧ w.Far n (t.castUp g)} := by
  have u (m k) (le : n ≤ m) :
      (w.liftSprint m k).Within {g | Rooted {w.place} g ∧ w.Far n (t.castUp g)} := by
    apply w.sprint_escape t.continuous_castUp (w.closed_far n)
    have eq := t.match_sprint good h hs m k (hn.trans_le le)
    rw [Matches] at eq
    rw [eq]
    exact t.sprint_down h hs _ _ _ (Nat.mul_pos t.prime.pos (hn.trans_le le))
      (le.trans (Nat.le_mul_of_pos_left _ t.prime.pos))
  rw [Spot.CI_lift, one_mul, one_mul]
  exact ((u _ _ (Nat.le_add_right n 2)).smul _).sub ((u _ _ le_rfl).smul _)

end Flight

end OAI.NumberTheory.RankCircuits.LT
