module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Wall

/-!
# Propagation across the diagonal

In the warm case, suppose we have Euclidean contraction and exactness
of the single tent sheet on the positive half-plane b≤t.
Then also on the negative half by reversal. Here we give a way to
splice to obtain exactness across the diagonal.

Key inputs: crossed apartment structure and contraction, even
across the corner where the bottoms *and* the tops are tied.
We use midpoint propagation in a two-dimensional slice.

Uses Conjecture.Template.Compass CAT propagation machinery; related in
technique to Conjecture.Recenter.Cross, Current.LatinSquare and OAI.NumberTheory.Transcendence.TensorRate.Rates.Antipodal.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel CAT GHZ.Apartment
open scoped unitInterval

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

structure Pitch (T : Tent X Y) : Prop extends T.Base where
  west' ⦃x : Four⦄ : x.1.2 ≤ x.2.2 → T.roof x = T.pair x
  north ⦃x y : Four⦄ :
    x.2.1 ≤ x.1.1 → y.2.1 ≤ y.1.1 →
    dist (T.roof x) (T.roof y) = dist (T.pair x) (T.pair y)

structure Spring (T : Tent X Y) : Prop extends Pitch T where
  single : Cheap Set.univ T.area T.single
  pair : Cheap Set.univ T.volume T.pair
  roof : Cheap Set.univ T.volume T.roof

def Positive (T : Tent X Y) : Prop :=
  ∀ ⦃x y : Duo⦄, x.1 ≤ x.2 → y.1 ≤ y.2 → Exact T.area T.single x y

namespace Spring

variable {T : Tent X Y} (s : Spring T)
include s

lemma full_of_top [Space X] [Space Y]
    (h : ∀ b u v, dist (T.single (b,u)) (T.single (b,v)) ^ 2 = T.rate/2 * (u-v)^2) :
    T.Full :=
  Tent.Warm.full ⟨s.single, s.pair, fun _ _ _ _ => s.roof trivial trivial,
    h, s.north le_rfl le_rfl⟩ s.toBase

lemma chambers (h : Positive T) :
    Chambers Set.univ T.area T.single (fun x => x.1 - x.2) where
  west _ _ _ _ x y := h (sub_nonpos.mp x) (sub_nonpos.mp y)
  east x y _ _ a b := by
    rw [Exact, s.reversal x.2 x.1 y.2 y.1, h (sub_nonneg.mp a) (sub_nonneg.mp b),
      T.area_d, T.area_d, add_comm]
  cut x y _ _ a b := by
    obtain ⟨t,p,q,e⟩ := secant a b
    refine ⟨_, p, q, trivial, ?_⟩
    rw [← e, blend_fst, blend_snd]
    simp only [blend,smul_eq_mul]
    ring

-- Hold the first pair of parameters fixed, at (-6,0).
private def slice (T : Tent X Y) (x : Duo) := T.roof ((-6,0),x)

private lemma cheap : Cheap Set.univ T.area (slice T) := by
  intro x y _ _
  unfold slice
  exact (s.roof trivial trivial).trans_eq (by rw [T.volume_d,T.area.self,zero_add])

private lemma upper {x y : Duo} (hx : 0 ≤ x.2) (hy : 0 ≤ y.2) :
    Exact T.area (slice T) x y ↔ Exact T.area T.single x y := by
  unfold Exact slice
  rw [s.west' hx,s.west' hy,s.right]

variable [Space Y]

private lemma back {x y z : Duo}
    (e : Exact T.area (slice T) x y)
    (g : Exact T.area (slice T) z (blend x y halfTime)) :
    Exact T.area (slice T) z x :=
  s.cheap.back trivial trivial e trivial halfTime (by norm_num) trivial g

/-- A transverse test in the single sheet. -/
lemma test (h : Positive T) : Exact T.area T.single (1,2) (1/2,0) := by
  -- In the east, measure from B=(0,-2) to the left.
  have l : Exact T.area (slice T) (0,-2) (-6,-2) := by
    unfold Exact slice
    rw [s.east (show (-6:ℝ) ≤ 0 by norm_num) (le_refl (-6:ℝ))
        (show (-2:ℝ) ≤ 0 by norm_num) (show (-2:ℝ) ≤ 0 by norm_num),
      turn, turn, s.right, h le_rfl (by norm_num)]
    simp [T.area_d]
  -- Cross the wall with bottoms tied; measure from B by propagation.
  have m : Exact T.area (slice T) (0,-2) (-6,2) := by
    apply s.back (y := (-6,-6))
    · unfold Exact slice
      rw [s.north le_rfl le_rfl, s.right]
      exact h (by norm_num) le_rfl
    · rwa [show blend ((-6,2) : Duo) (-6,-6) halfTime = (-6,-2) by ext <;> norm_num [blend]]
  -- IteratedPeriods propagate in the west.
  have a : Exact T.area (slice T) (0,-2) (1,2) := by
    apply s.back (y := (-13,2))
    · exact (s.upper (by norm_num) (by norm_num)).mpr (h (by norm_num) (by norm_num))
    · rwa [show blend ((1,2) : Duo) (-13,2) halfTime = (-6,2) by ext <;> norm_num [blend]]
  -- The midpoint now crosses the diagonal in western coordinates!
  apply (s.upper (by norm_num) le_rfl).mp
  rw [← show blend ((0,-2) : Duo) (1,2) halfTime = (1/2,0) by ext <;> norm_num [blend],
    Exact,s.cheap.chord trivial trivial a _ trivial,dist_comm,
    dist_chord_right,mul_pow,a,T.area.right]

lemma full [Space X] (h : Positive T) : T.Full := by
  apply s.full_of_top
  intro b u v
  rw [(s.chambers h).propagate s.single trivial trivial
      (by norm_num) (by norm_num) (s.test h) trivial trivial,T.area_d]
  ring

end Spring
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
