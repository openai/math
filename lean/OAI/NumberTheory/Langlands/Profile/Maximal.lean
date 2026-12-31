module

public import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Mass-maximal subprofiles

The profiles are actual functions with a pseudometric, so we ask
maximality only in mass (quotient order), not pointwise.
-/

public section
namespace OAI.NumberTheory.Langlands.Profile

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

theorem exists_tendsto_of_monotone {B : Profile G} {f : ℕ → Profile G} (hf : Monotone f)
    (hb : ∀ n, f n ≤ B) :
    ∃ x ≤ B, (∀ n, f n ≤ x) ∧ Tendsto f atTop (𝓝 x) := by
  let g := fun x => ⨆ n, f n x
  have hbd x : BddAbove (range fun n => f n x) := ⟨B x, by rintro _ ⟨n,rfl⟩; exact hb n x⟩
  have hle n x : f n x ≤ g x := le_ciSup (hbd x) n
  have hg x : g x ≤ B x := ciSup_le fun n => hb n x
  have hz x : 0 ≤ g x := ((f 0).nonneg_apply x).trans (hle _ _)
  let u : Profile G := ⟨g, B.isSignal.of_norm_le_norm
    (Measurable.iSup fun n => (f n).measurable)
    (fun x => by rw [Real.norm_of_nonneg (hz x), norm_apply]; exact hg x), hz⟩
  exact ⟨u, hg, hle, tendsto_of_dominated _ (.of_forall fun x =>
    tendsto_atTop_ciSup (fun _ _ h => hf h x) (hbd x)) (.of_forall hb)⟩

private theorem attain {X : Type*} [Preorder X] (m : X → ℝ) (hm : Monotone m) (x : X)
    (h : ∀ f : ℕ → X, Monotone f → ∃ x, ∀ n, f n ≤ x) :
    ∃ x : X, ∀ y, x ≤ y → m y ≤ m x := by
  classical
  obtain ⟨r,hr⟩ := exists_surjective_nat ℚ
  have step (n : ℕ) (x : X) :
      ∃ y ≥ x, (∃ z ≥ x, r n < m z) → r n < m y := by
    by_cases H : ∃ z ≥ x, r n < m z
    · obtain ⟨z,hz,hz'⟩ := H
      exact ⟨z,hz,fun _ => hz'⟩
    · exact ⟨_,le_rfl,fun h => (H h).elim⟩
  choose g hg hg' using step
  let f : ℕ → X := Nat.rec x g
  obtain ⟨y, hy⟩ := h f (monotone_nat_of_le_succ fun n => hg _ _)
  refine ⟨y, fun z hz => le_of_not_gt fun h => ?_⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  obtain ⟨n,rfl⟩ := hr q
  have hstep := hg' n (f n) ⟨z,(hy n).trans hz,hq'⟩
  exact (hq.trans hstep).not_ge (hm (hy (n+1)))

/-- A profile with no proper (in mass) larger witness. -/
theorem mass_maximal {B : Profile G} {P : Profile G → Prop} (h : P 0)
    (hlim : ∀ {f : ℕ → Profile G} {x}, Monotone f → (∀ n, P (f n)) →
      (∀ n, f n ≤ x) → x ≤ B → Tendsto f atTop (𝓝 x) → P x) :
    ∃ x ≤ B, P x ∧ ∀ y, x ≤ y → y ≤ B → P y → y.mass ≤ x.mass := by
  let X := {x // x ≤ B ∧ P x}
  have hu (f : ℕ → X) (hf : Monotone f) : ∃ x, ∀ n, f n ≤ x := by
    have hm : Monotone (fun n => (f n).1) := fun _ _ h => hf h
    obtain ⟨x,hx,hub,ht⟩ := exists_tendsto_of_monotone hm (fun n => (f n).2.1)
    exact ⟨⟨x,hx,hlim hm (fun n => (f n).2.2) hub hx ht⟩,hub⟩
  obtain ⟨x,hx⟩ := attain (fun x : X => x.1.mass)
    (fun _ _ h => mass_le_mass h) ⟨0,bot_le,h⟩ hu
  exact ⟨x.1,x.2.1,x.2.2,fun y h hy hP => hx ⟨y,hy,hP⟩ h⟩

/-- A profile with no proper (in mass) smaller witness. -/
theorem mass_minimal {B : Profile G} {P : Profile G → Prop} (h : P B)
    (hlim : ∀ {f : ℕ → Profile G} {x}, Antitone f → (∀ n, P (f n)) →
      (∀ n, x ≤ f n) → (∀ n, f n ≤ B) → Tendsto f atTop (𝓝 x) → P x) :
    ∃ x ≤ B, P x ∧ ∀ y, y ≤ x → P y → x.mass ≤ y.mass := by
  let Q x := P (B - x)
  have h0 : Q 0 := by simpa [Q]
  obtain ⟨x,hx,hQ,hmax⟩ := mass_maximal (B := B) h0 (fun {f x} hf hP hub _ ht =>
    hlim (f := fun n => B - f n) (fun _ _ h => tsub_le_tsub_left (hf h) _) hP
      (fun n => tsub_le_tsub_left (hub n) _) (fun _ => tsub_le_self)
      (tendsto_const_nhds.sub ht))
  refine ⟨B - x, tsub_le_self, hQ, fun y hy hP => ?_⟩
  have hle := hy.trans tsub_le_self
  have hh := hmax (B - y)
    (by simpa [tsub_tsub_cancel_of_le hx] using tsub_le_tsub_left hy B)
    tsub_le_self (by simpa [Q, tsub_tsub_cancel_of_le hle])
  rw [mass_sub_of_le hle] at hh
  rw [mass_sub_of_le hx]
  exact sub_le_comm.mp hh

end OAI.NumberTheory.Langlands.Profile
