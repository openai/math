module
public import OAI.NumberTheory.RankCircuits.Pas.Recurrence.Cloud
public import OAI.NumberTheory.RankCircuits.Pas.Recurrence.Return
public import OAI.NumberTheory.RankCircuits.NSA.Real

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth

structure Rotor (X : Type*) where
  /-- Standard parameters. -/
  C : ℝ
  θ : ℝ
  /-- Recurrence parameters. -/
  p : ℤˢ
  a : ℤˢ
  step : ℤ → ℝˢ
  /-- If false, only have positive-index speed bound. -/
  full : Prop

  d : X → X → ℝˢ
  o : X
  M : ℤ → ℤˢ → X → X

namespace Rotor
variable {X : Type*} (r : Rotor X)

/-- Tags in the model. -/
def has (j : ℤ) := 0 ≤ j ∨ r.full
/-- Tags already with speed bounds for every shift. -/
def warm (j : ℤ) := 0 < j ∨ r.full
/-- Angle in tag normalization. -/
def arc (j : ℤ) (k : ℤˢ) := (k:ℝˢ) * r.step j

structure Good : Prop where
  C_nn : 0 ≤ r.C
  p_pos : 0 < r.p
  phase : HasSt ((r.a:ℝˢ) / hsqrt r.p) (2 * Real.cos r.θ)
  step_next (j) : r.has j → r.step (j+1) = hsqrt r.p * r.step j
  step_pos (j) : r.has j → 0 < r.step j
  step_tiny (j) : r.has j → r.step j ≺ 1
  fog : CloudFog r.d
  iso (j) : r.has j → ∀ k x y, r.d (r.M j k x) (r.M j k y) = r.d x y
  add (j) : r.has j → ∀ k l, r.arc j k ≼ 1 → r.arc j l ≼ 1 →
    r.d (r.M j k (r.M j l r.o)) (r.M j (k+l) r.o) ≺ 1
  comm (i j) : (i = 0 ∨ i = 1 ∨ j = i+1) → r.has i → r.has j → ∀ k l, r.arc i k ≼ 1 → r.arc j l ≼ 1 →
    Function.Commute (r.M i k) (r.M j l)
  speed (j) : r.warm j → ∀ k, r.arc j k ≼ 1 →
    r.d (r.M j k r.o) r.o ≤ₐ[2] std r.C * |r.arc j k|
  relation (j) : r.has j → ∀ k, r.arc (j+2) k ≼ 1 →
    r.d (r.M j (r.p*k) r.o) (r.M (j+1) (r.a*k) (r.M (j+2) (-k) r.o)) ≺ 1

lemma arc_add (j k l) : r.arc j (k+l) = r.arc j k + r.arc j l := by
  simp only [arc]
  generalize r.step j = s
  standardize
  push_cast
  ring

lemma arc_neg (j k) : r.arc j (-k) = -r.arc j k := by
  simp only [arc]
  generalize r.step j = s
  standardize
  push_cast
  ring

variable {r} {j : ℤ}

lemma warm.has (h : r.warm j) : r.has j := h.imp le_of_lt id
lemma has.next (h : r.has j) : r.warm (j+1) := h.imp (by omega) id
lemma has.next₂ (h : r.has j) : r.warm (j+2) := h.imp (by omega) id

namespace Good
variable (h : r.Good)
include h

lemma arc_p (hj : r.has j) (k) :
    r.arc j (r.p*k) = r.arc (j+2) k := by
  unfold arc
  rw [show j+2 = j+1+1 by omega, h.step_next _ hj.next.has, h.step_next _ hj]
  have hp := h.p_pos
  generalize r.p = p at hp ⊢
  generalize r.step j = s
  standardize with hp
  push_cast
  linear_combination -(k:ℝ) * s * Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)

lemma arc_a (hj : r.has j) (k) :
    r.arc (j+1) (r.a*k) = ((r.a:ℝˢ)/hsqrt r.p) * r.arc (j+2) k := by
  unfold arc
  rw [show j+2 = j+1+1 by omega, h.step_next _ hj.next.has]
  have hp := h.p_pos
  generalize r.p = p at hp ⊢
  generalize r.step (j+1) = s
  generalize r.a = a
  standardize with hp
  push_cast
  field_simp

lemma speed_all (hj : r.has j) {k} (hk : r.arc j k ≼ 1)
    (hd : r.warm j ∨ r.p ∣ k) :
    r.d (r.M j k r.o) r.o ≤ₐ[2] std (4*r.C) * |r.arc j k| := by
  have hn : 0 ≤ std r.C := std_strictMono.monotone h.C_nn
  have he : std (4*r.C) = 4 * std r.C := std_mul ..
  rw [he]
  rcases hd with hw | ⟨k, rfl⟩
  · trop +ring only [hn, h.speed _ hw _ hk, std r.C * |r.arc j k|]
  rw [h.arc_p hj] at hk ⊢
  have ht : |(r.a:ℝˢ)/hsqrt r.p| ≤ 3 := by
    have b : |2 * Real.cos r.θ| < 3 := by
      rw [abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)]
      linarith [Real.abs_cos_le_one r.θ]
    shadow_part ℝˢ [h.phase] at b
    trop only [b]
  have hm : |r.arc (j+1) (r.a*k)| ≤ 3 * |r.arc (j+2) k| := by
    rw [h.arc_a hj, abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  have sp := h.speed _ hj.next _ (show r.arc (j+1) (r.a*k) ≼ 1 by trop only [hm,hk])
  have sq := h.speed _ hj.next₂ (-k) (by rw [arc_neg]; trop only [hk])
  rw [arc_neg, abs_neg] at sq
  have t := h.fog.tri (r.M (j+1) (r.a*k) (r.M (j+2) (-k) r.o)) (r.M (j+1) (r.a*k) r.o) r.o
  rw [h.iso _ hj.next.has] at t
  trop +ring only [sp,sq,t,
    h.fog.tri (r.M j (r.p*k) r.o) (r.M (j+1) (r.a*k) (r.M (j+2) (-k) r.o)) r.o,
    h.relation _ hj _ hk, mul_le_mul_of_nonneg_left hm hn]

end Good

structure Shot (r : Rotor X) (j : ℤ) (k : ℤˢ) (x : ℝ) : Prop where
  hj : r.has j
  st : HasSt (r.arc j k) x
  dvd : r.warm j ∨ r.p ∣ k

variable {k l : ℤˢ} {x y : ℝ}

lemma Shot.fin (p : r.Shot j k x) : r.arc j k ≼ 1 := by
  trop only [p.st]

lemma Shot.add (p : r.Shot j k x) (q : r.Shot j l y) :
    r.Shot j (k+l) (x+y) where
  hj := p.hj
  st := by rw [arc_add]; exact p.st.add q.st
  dvd := by
    by_cases h : r.warm j
    · exact .inl h
    · exact .inr (dvd_add (p.dvd.resolve_left h) (q.dvd.resolve_left h))

lemma Shot.neg (p : r.Shot j k x) : r.Shot j (-k) (-x) where
  hj := p.hj
  st := by rw [arc_neg]; exact p.st.neg
  dvd := p.dvd.imp id dvd_neg.mpr

namespace Good
variable (h : r.Good)
include h

lemma finite (p : r.Shot j k x) : r.d (r.M j k r.o) r.o ≼ 1 := by
  trop only [p.fin, h.speed_all p.hj p.fin p.dvd, h.fog.nonneg (r.M j k r.o) r.o]

lemma zero (p : r.Shot j k 0) : r.d (r.M j k r.o) r.o ≺ 1 := by
  have hz : r.arc j k =ₐ[2] 0 := p.st
  trop only [hz,h.speed_all p.hj p.fin p.dvd,h.fog.nonneg (r.M j k r.o) r.o]

lemma exists_shot (hj : r.has j) (x : ℝ) : ∃ k, r.Shot j k x := by
  obtain ⟨k,hk⟩ : ∃ k, |r.arc (j+2) k - std x| ≤ r.step (j+2) := by
    unfold arc
    have hs := h.step_pos _ hj.next₂.has
    generalize r.step (j+2) = s at hs ⊢
    standardize with hs
    refine ⟨⌊x/s⌋, ?_⟩
    have h₁ := (le_div_iff₀ hs).mp (Int.floor_le (x/s))
    have h₂ := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x/s))
    rw [abs_le]; constructor <;> linarith
  refine ⟨r.p*k, hj, ?_, .inr (dvd_mul_right ..)⟩
  rw [h.arc_p hj]
  trop only [hk,h.step_tiny _ hj.next₂.has]

abbrev Dome := CloudFog.Cloud h.fog r.o

def base : Dome h := h.fog.drop _ (h.fog.self_finite _)

def swing (p : r.Shot j k x) : h.Dome → h.Dome :=
  h.fog.via (r.M j k) (h.iso _ p.hj k) (h.finite p)

lemma swing_iso (p : r.Shot j k x) : Isometry (h.swing p) :=
  h.fog.isometry_via _ _ _

lemma swing_base (p : r.Shot j k x) :
    h.swing p h.base = h.fog.drop _ (h.finite p) :=
  rfl

lemma swing_add (p : r.Shot j k x) (q : r.Shot j l y) :
    h.swing p (h.swing q h.base) = h.swing (p.add q) h.base := by
  rw [swing_base,swing_base,swing,CloudFog.via_drop,CloudFog.drop_eq]
  exact h.add _ p.hj _ _ p.fin q.fin

lemma swing_zero (p : r.Shot j k x) (hx : x = 0) : h.swing p h.base = h.base := by
  subst x
  rw [swing_base]
  exact (h.fog.drop_eq _ _).mpr (h.zero p)

lemma swing_eq (p : r.Shot j k x) (q : r.Shot j l x) :
    h.swing p h.base = h.swing q h.base := by
  apply (h.swing_iso q.neg).injective
  rw [swing_add,swing_add,h.swing_zero _ (neg_add_cancel _),h.swing_zero _ (neg_add_cancel _)]

lemma swing_comm {i : ℤ} (p : r.Shot i k x) (q : r.Shot j l y)
    (hi : i = 0 ∨ i = 1 ∨ j = i+1) :
    Function.Commute (h.swing p) (h.swing q) := by
  intro u
  induction u using h.fog.induction with | drop z hz =>
  unfold swing
  simp only [CloudFog.via_drop, CloudFog.drop_eq]
  rw [h.comm i j hi p.hj q.hj _ _ p.fin q.fin, h.fog.self]
  trop

open scoped Classical in
/-- Choose lifts; dummy identity outside the model. -/
def ray (j : ℤ) (x : ℝ) : h.Dome → h.Dome :=
  if hj : r.has j then h.swing (h.exists_shot hj x).choose_spec else id

lemma ray_base (p : r.Shot j k x) : h.ray j x h.base = h.fog.drop _ (h.finite p) := by
  rw [ray,dite_eq_left p.hj,h.swing_eq _ p,swing_base]

lemma ray_two {i : ℤ} (p : r.Shot i k x) (q : r.Shot j l y)
    (hi : i = 0 ∨ i = 1 ∨ j = i+1) :
    h.ray i x (h.ray j y h.base) = h.swing p (h.swing q h.base) := by
  rw [ray,dite_eq_left p.hj,ray,dite_eq_left q.hj,h.swing_eq _ q,h.swing_comm _ q hi,
     h.swing_eq _ p,h.swing_comm p q hi]

lemma recu (hj : r.has j) (x : ℝ) :
    h.ray j x h.base =
      h.ray (j+1) (2 * Real.cos r.θ * x) (h.ray (j+2) (-x) h.base) := by
  obtain ⟨k,b⟩ := h.exists_shot hj.next₂.has x
  have a : r.Shot (j+1) (r.a*k) (2 * Real.cos r.θ * x) :=
    ⟨hj.next.has, by rw [h.arc_a hj]; exact h.phase.mul b.st, .inl hj.next⟩
  have p : r.Shot j (r.p*k) x :=
    ⟨hj, by rw [h.arc_p hj]; exact b.st, .inr (dvd_mul_right ..)⟩
  rw [h.ray_base p, h.ray_two a b.neg (.inr (.inr (by omega))),
    swing_base,swing,CloudFog.via_drop,CloudFog.drop_eq]
  exact h.relation _ hj k b.fin

lemma ray_comm {i : ℤ} (hi : i = 0 ∨ i = 1) (x y : ℝ) :
    Function.Commute (h.ray i x) (h.ray j y) := by
  unfold ray
  rw [dite_eq_left (show r.has i from .inl (by omega))]
  split
  · exact h.swing_comm _ _ (hi.imp id Or.inl)
  · intro; rfl

lemma has_ray_dist (p : r.Shot j k x) (v : X) (hv : r.d v r.o ≼ 1) :
    HasSt (r.d (r.M j k r.o) v) (dist (h.ray j x h.base) (h.fog.drop v hv)) := by
  rw [h.ray_base p]
  exact h.fog.has_dist _ _

theorem roll : Roll h.base h.ray r.θ (4*r.C) where
  recu j hj := h.recu (.inl hj)
  iso j x := by
    rw [ray]
    split
    · exact h.swing_iso _
    · exact isometry_id
  add j x y := by
    by_cases hj : r.has j
    · simp only [ray, dite_eq_left hj]
      rw [swing_add]
      exact h.swing_eq _ _
    · simp [ray, hj]
  speed j x := by
    by_cases hj : r.has j
    · obtain ⟨k,p⟩ := h.exists_shot hj x
      rw [h.ray_base p]
      unfold base
      have hst : HasSt (std (4*r.C)) (4*r.C) := by
        change std (4*r.C) =ₐ[2] std (4*r.C)
        trop
      shadow_part ℝˢ [h.fog.has_dist (h.finite p) (h.fog.self_finite _), hst, p.st]
      exact h.speed_all hj p.fin p.dvd
    · simpa only [ray,dite_eq_right hj,id_eq,dist_self] using
        mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.C_nn) (abs_nonneg x)
  comm0 _ _ _ := h.ray_comm (.inl rfl) _ _
  comm1 _ _ _ := h.ray_comm (.inr rfl) _ _

/-- RMT upper bound from all positive tags. -/
theorem return_le (v : X) (hv : r.d v r.o ≼ 1) (B : ℝ)
    (hp : r.p ∣ k) (hk : HasSt (r.arc 0 k) x)
    (hB : ∀ j : ℤ, 0 < j → ∀ l, HasSt (r.arc j l) x → r.d (r.M j l r.o) v ≤ₐ[2] std B) :
    r.d (r.M 0 k r.o) v ≤ₐ[2] std B := by
  have e := h.roll.zero_le x (h.fog.drop v hv) B (by
    intro j hj
    obtain ⟨l,q⟩ := h.exists_shot (.inl hj.le) x
    shadow_part ℝˢ [h.has_ray_dist q v hv]
    exact hB j hj l q.st)
  have p : r.Shot 0 k x := ⟨.inl le_rfl,hk,.inr hp⟩
  shadow_part ℝˢ [h.has_ray_dist p v hv] at e
  exact e

/-- POR uniform phase-return error. -/
theorem return_wobble (hf : r.full) {i : ℤ}
    (hk : HasSt (r.arc j k) x) (hl : HasSt (r.arc i l) x) :
    r.d (r.M j k r.o) (r.M i l r.o) ≤ₐ[2] std (Roll.wobble r.θ (4*r.C) x i j) := by
  have p : r.Shot j k x := ⟨.inr hf,hk,.inl (.inr hf)⟩
  have q : r.Shot i l x := ⟨.inr hf,hl,.inl (.inr hf)⟩
  have e := h.roll.le_wobble (fun _ => h.recu (.inr hf)) i j x
  rw [h.ray_base p,h.ray_base q] at e
  shadow_part ℝˢ [h.fog.has_dist (h.finite p) (h.finite q)] at e
  exact e

/-- POR plane formula. -/
theorem formula (hf : r.full) {k₀ k₁ : ℤˢ}
    (hk : HasSt (r.arc j k) x)
    (h₀ : HasSt (r.arc 0 k₀) (Roll.va r.θ (j*r.θ)*x))
    (h₁ : HasSt (r.arc 1 k₁) (Roll.vb r.θ (j*r.θ)*x)) :
    r.d (r.M j k r.o) (r.M 0 k₀ (r.M 1 k₁ r.o)) ≺ 1 := by
  have e := h.roll.formula_all (fun _ => h.recu (.inr hf)) j x
  have shot (i l y) (hl : HasSt (r.arc i l) y) : r.Shot i l y := ⟨.inr hf,hl,.inl (.inr hf)⟩
  rw [h.ray_base (shot _ _ _ hk), Roll.beam,
    h.ray_two (shot _ _ _ h₀) (shot _ _ _ h₁) (.inl rfl),
    swing_base,swing,CloudFog.via_drop,CloudFog.drop_eq] at e
  exact e

end Good
end Rotor
end OAI.NumberTheory.RankCircuits.Pas
