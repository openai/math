module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Deck
public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Wax
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Book.Book
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Reading the two ends
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real _root_.Filter

@[expose] public section

open Panel

variable {Y M : Type} [Finite Y] [AddCommGroup Y] [Finite M] [AddCommGroup M]
variable {m : ℕ}
local notation "I" => Fin (m^2)
local notation "Ω" => Deck Y I M
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable {P : Panel (Deck Y (Fin (m^2)) M) C D} {X : C} {A η : ℝ}
variable {ι : Type} [Fintype ι] {L : Layout X ι}

/-- Variance cost thresholds. -/
structure Cassette (m : ℕ) (A η : ℝ) : Prop where
  pos : 1 ≤ (m:ℝ)
  near : √2 + 3 * noise A η ≤ 2
  gap : 2 * hiss A η ≤ 1/m
  miss : 8 * noise A η ≤ 1/m

structure Calibrated (P : Panel Ω C D) (X : C) (A η : ℝ) : Prop
    extends Booth P X A η, Cassette m A η where
  rate : P.rate * log (Nat.card M) = 1

namespace Calibrated

variable (b : Calibrated P X A η)
include b

variable [EvalAPI] [BookAPI]

local notation "N" => dark P X
local notation "Z" => P.book X chorus.point

/-- Final flag entails properties amenable to summing over sides. -/
structure Flushed (P : Panel Ω C D) (X : C) (i : I) (u : Flag P X) : Prop where
  gap : slit (ambient P X) (dark P X) u ≤ 1/m
  near : dist u (ambient P X) ≤ 2
  miss : dist (coneAdd (coneAdd u (dark P X)) (P.book X chorus.point))
    (P.book X (omitted i).point) ≤ 1/m

lemma flushed (h : L.Fine η) (d : ι → M → Y) (i : I) (σ : ι → Equiv.Perm M)
    {u} (s : Shot P A η L (fun j => (veil (d j) (solo i (σ j))).point) u) :
    Flushed P X i u := by
  exact ⟨(b.toBooth.slit_le h s).trans b.gap,
    (b.toBooth.face h s (fun _ => by rw [veil_energy,b.rate])).trans b.near,
    (b.toBooth.exchange h s chorus (omitted i) (fun _ _ => solo_add ..)).trans b.miss⟩

omit [LengthComplete C] [EvalAPI] in
lemma slack {u} (hu : ∀ i, Flushed P X i (u i)) :
    Slack (ambient P X) N u := by
  have hm : 0 < m := by exact_mod_cast zero_lt_one.trans_le b.pos
  have : Nonempty I := ⟨⟨0,by positivity⟩⟩
  refine ⟨fun i => (hu i).gap, fun i => (hu i).near, slack_sum _
    (fun i => P.book X (omitted i).point) Z ?_ (fun i => (hu i).miss) ?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [Book.dist_zero_sq, chorus_energy, Fintype.card_fin, Nat.cast_pow,
      book_rate, b.norm, one_mul, mul_left_comm, b.rate, mul_one]
  · intro x
    simpa only [Fintype.card_fin, Nat.cast_pow] using chorus_sum (P.book X) x

lemma auditionDebt (h : L.Fine η) {d : ι → M → Y} {u y} {z}
    (s : Shot P A η L (fun j => (veil (d j) 0).point) u) (t : Shot P A η L z y)
    {e : ℝ} (he : 0 ≤ e)
    (audition : ∀ j, let W := (L.split.block j).obj;
      -(len C W * e) ≤ pairing (P.book W (veil (d j) 0).negPoint) (P.book W (z j))) :
    -(2*e + 2*hiss A η) ≤ pairing y u + pairing y (dark P X) := by
  simpa [dark] using b.toBooth.hear h t s (b.toBooth.constant h darkCheap)
    (le_refl 0) he (fun j => by
      dsimp only
      rw [pairing_comm, pairing_comm _ (P.book _ (BookPoint.const (-1))), ← Book.pairing_shift,
        ← Reading.negPoint, zero_sub, mul_neg]
      exact audition j)

def gain (P : Panel Ω C D) (X : C) (x : Flag P X) : ℝ :=
  pairing (P.book X chorus.point) x + pairing (dark P X) x

lemma start (h : L.Fine η) {d : ι → M → Y} {u}
    (s : Shot P A η L (fun j => (veil (d j) 0).point) u) :
    1 - (η^4 + 4*hiss A η) ≤ gain P X u + gain P X N := by
  unfold gain
  linear_combination
    b.toBooth.income h s (fun _ => by rw [veil_energy,b.rate]) +
    b.auditionDebt h s (b.toBooth.constant h (cheap_point chorus)) (le_refl 0)
      (fun _ => by simp [chorus_start])

variable {J : Type} [Fintype J] [Nonempty J]

omit b [EvalAPI]
def fee (n : ℕ) (A η e : ℝ) :=
  η^4 + 4*hiss A η + n * (2*e + 2*hiss A η)

omit [LengthComplete C] in
lemma taut (y : J → Flag P X) (v : I → Flag P X)
    (p : Reading Y) (e : ℝ) (B : ℝ)
    (earn : ∀ i, 1 - (η^4 + 4*hiss A η) ≤ gain P X (v i) + gain P X N)
    (cross : ∀ i j, -(2*e + 2*hiss A η) ≤ pairing (y j) (v i) + pairing (y j) N)
    (small : fee (Fintype.card J) A η e ≤ 1/2)
    (norm : len C X = 1)
    (size : √(P.rate * (p.point.energy + log (Nat.card M))) + 1 ≤ B)
    (through : ∀ x,
      let a := P.book X (wrap p).point
      ∑ j, pairing (coneAdd (y j) a) x ≤ pairing
        (coneAdd (dilate (Fintype.card J - 1) a) (P.book X (wrap ⊤).point)) x + dist x 0) :
    Taut N B v := by
  refine ⟨fun x => (∑ j, pairing (y j) x) + gain P X x, ?_, ?_, ?_, ?_⟩
  · intro x z
    have h (t : Flag P X) : pairing t x + pairing t z ≤ pairing t (coneAdd x z) := by
      rw [pairing_comm t, pairing_comm t, pairing_comm t]; exact pairing_coneAdd_ge ..
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h (y j))
    rw [Finset.sum_add_distrib] at sum
    unfold gain
    linear_combination sum + h Z + h N

  · intro x r hr
    simp [gain, pairing_dilate_right _ _ hr, mul_add, Finset.mul_sum]
  · intro x
    let a := P.book X (wrap p).point
    let f := P.book X (wrap ⊤).point
    let H := P.book X (hole p).point
    let W := coneAdd (coneAdd H N) Z
    have hw : coneAdd f W = a := balance ..
    let n : ℝ := Fintype.card J
    have one : 1 ≤ n := by unfold n; exact_mod_cast Fintype.card_pos
    have hn := sub_nonneg.mpr one
    have pn := zero_le_one.trans one
    have h₁ : coneAdd (dilate (n-1) a) f = sector f W n (n-1) := by
      rw [← hw, dilate_coneAdd _ _ hn]
      simpa [sector] using coneAdd_sector f W hn hn zero_le_one (le_refl 0)
    have h₂ : coneAdd (coneAdd (dilate (n-1) a) f) W = dilate n a := by
      rw [h₁, ← hw, dilate_coneAdd _ _ pn]
      simpa [sector] using coneAdd_sector f W pn hn (le_refl 0) zero_le_one
    have sum : (∑ j, pairing (y j) x) + n * pairing a x ≤
        pairing (coneAdd (dilate (n-1) a) f) x + dist x 0 := by
      simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum (fun j _ => pairing_coneAdd_ge (y j) a x)).trans (through x)
    have k := pairing_coneAdd_ge (coneAdd (dilate (n-1) a) f) W x
    rw [h₂, pairing_dilate _ _ pn] at k
    have len : dist H 0 + 1 ≤ B := by
      rw [← Real.sqrt_sq (dist_nonneg (x:=H) (y:=0))]
      unfold H
      rwa [Book.dist_zero_sq, hole_energy, book_rate, norm, one_mul]
    unfold W at k
    unfold gain
    linear_combination k + sum + pairing_coneAdd_ge H N x +
      pairing_coneAdd_ge (coneAdd H N) Z x + (abs_le.mp (abs_pairing_le H x)).1 +
      (dist x 0) * len
  · intro i
    have s := Finset.sum_le_sum (s := Finset.univ) (fun j _ => cross i j)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib] at s
    unfold fee at small
    linear_combination earn i + s + small

end Calibrated
end
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
