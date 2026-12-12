module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.ResidueAverages

/-!
# ShearRoutes means
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

open Filter Set
open scoped Alphabet unitInterval

variable [Digit] {ι : Type*} {B : Batch ι}

variable [Arena.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

namespace AverageRule

open OAI.NumberTheory.Transcendence.Schanuel.CAT

omit [Digit] [Arena.Facts] in
theorem geo_aux (z : Bool → ℝ) (t : I) {m : ℝ}
    (h : m ≤ (1-t : ℝ) * z false + t * z true) :
    ∃ b, m ≤ z b := by
  rcases le_total (z false) (z true) with p|p
  · exact ⟨true, by nlinarith [t.2.2]⟩
  · exact ⟨false, by nlinarith [t.2.1]⟩

@[expose] def geo (B : Batch ι) (t : ι → I) : AverageRule B (fun _ => Bool) where
  inhabited' _ := inferInstance
  reg _ := True
  apply {i} _ x := chord (x false) (x true) (t i)
  reg_const _ := trivial
  apply_const _ := chord_same ..
  reg_comp _ _ _ := trivial
  caps_apply _ hc := (hc false).chord (hc true) _
  defect_apply _ _ _ := geo_aux _ _ (Arena.defect_chord ..)
  length_apply {i} _ _ _ _ _ _ := geo_aux _ (t i) (by rw [Arena.length_chord, Arena.length_chord]; exact le_of_eq (by ring))

open Classical in
@[expose] def duo (x y : Obj B X) (s : ι → Bool) : Obj B X :=
  if ∀ᶠ i in B.U, s i = true then y else x

theorem geo_mean (x y : Obj B X) (t : I) :
    (geo B (fun _ => t)).ArithmeticOrbits (duo x y) (x.geo y t) := by
  obtain ⟨l, u, hx, hy⟩ := x.live_rep.bounded.pair y.live_rep.bounded
  refine ⟨fun i s => if s then y.rep i else x.rep i,
    ⟨Eventually.of_forall (fun _ => trivial), ⟨l, u, ?_⟩, ?_⟩, x.shows.geo y.shows t⟩
  · filter_upwards [hx, hy] with i hx hy s
    cases s
    · exact hx
    · exact hy
  · intro s
    unfold duo
    split
    · rename_i h
      exact y.shows.congr_eventually (h.mono fun _ hi => (ite_eq_left hi).symm)
    · rename_i h
      exact x.shows.congr_eventually ((Ultrafilter.eventually_not.mpr h).mono
        fun _ hi => (ite_eq_right hi).symm)

end AverageRule

theorem Tuned.geo {f : Obj B X → Obj B Y} (hf : Tuned f) {a b x y} (h : Retains f a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (t : I) :
    f (x.geo y t) = (f x).geo (f y) t := by
  apply (hf.mean h (AverageRule.geo_mean x y t) (fun _ => by unfold AverageRule.duo; split <;> assumption)).unique
  classical
  have e : f ∘ AverageRule.duo x y = AverageRule.duo (f x) (f y) := funext fun _ => apply_ite ..
  rw [e]
  exact AverageRule.geo_mean ..
