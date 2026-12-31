module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Mirror
import OAI.NumberTheory.Langlands.CAT0ParallelSet
import OAI.NumberTheory.Langlands.Tits.TitsCone

/-!
# Jitter cancellation

With at least one spare wire, infinitesimal changes of the auxiliary
columns do not affect echoes. The trick is to add an orthogonal pure
auxiliary line and cancel it back, using only span, mirror, and CAT(0).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar

open EN Probability.Langlands.Cov Noise Fwd Stem

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I : Type} [Fintype υ]
  (c : Calendar s υ I)


open scoped InnerProductSpace
open Response

variable {κ ι m n : Type} [Fintype ι] [DecidableEq ι]
  (l : ι → ℕ)

/-- Peel off a transverse auxiliary line. -/
private theorem peel {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X]
    {x j p n : X} (h : ConeOpposite p n)
    (hp : dist p 0 ^ 2 = 1)
    (hj : dist j 0 ^ 2 = dist x 0 ^ 2 + 1)
    (hpj : 1 ≤ pairing p j)
    (hxj : dist x 0 ^ 2 ≤ pairing x j)
    (hx : 0 ≤ pairing x n) :
    x = coneAdd j n := by
  have s : dist (coneAdd j n) 0 ^ 2 ≤ dist x 0 ^ 2 := by
    rw [← pairing_self, pairing_coneAdd_self, pairing_self, hj, pairing_self, ← h.radius_eq, hp]
    rw [pairing_comm] at hpj
    linarith only [hpj, h.sum_le j]
  have p : dist x 0 ^ 2 ≤ pairing x (coneAdd j n) := by
    rw [pairing_comm] at hxj hx ⊢
    exact le_trans (by linarith only [hxj, hx]) (pairing_coneAdd_ge ..)
  rw [pairing] at p
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm (by linarith only [p,s]) (sq_nonneg _)


variable [Fintype m] {c}

omit [DecidableEq ι] in
private theorem spare {x : m → c.StemVec ι} (hx : c.Free x)
    (hlt : Fintype.card m < Fintype.card ι) :
    ∃ u : Vec ι, ‖u‖ = 1 ∧ (∀ j, ⟪coast (x j), u⟫_ℂ = 0) ∧
      u ∉ Submodule.span ℂ (Set.range (coast ∘ x)) := by
  let S := Submodule.span ℂ (Set.range (coast ∘ x))
  have hs : Module.finrank ℂ S = _ := finrank_span_eq_card hx
  have : Nontrivial (↥(Sᗮ)) := by
    rw [Submodule.nontrivial_iff_ne_bot, Ne, Submodule.orthogonal_eq_bot_iff]
    intro h
    rw [h, finrank_top, finrank_euclideanSpace] at hs
    exact hlt.ne' hs
  obtain ⟨z,hz⟩ := exists_ne (0 : ↥(Sᗮ))
  let y := (‖z‖ : ℂ)⁻¹ • z
  have hy : ‖y.val‖ = 1 := by
    change ‖y‖ = 1
    simp [y, norm_smul, hz]
  refine ⟨y.val,hy,fun j ↦ y.property _ (Submodule.subset_span ⟨j,rfl⟩),fun h ↦ ?_⟩
  rw [inner_self_eq_zero.mp (y.property _ h), norm_zero] at hy
  exact zero_ne_one hy

namespace Fixture

open Probability.Langlands

variable [hc : Fact c.Valid] [Thermal] [Fuzz] [Fintype κ] {l}
  (D : c.Fixture l) (R : c.Keys κ) (b : Ori) (v : m → c.Mark κ)
  {x y : m → c.StemVec ι}
include D

private theorem nudge (hx : c.Free x)
    (z : c.StemVec ι) (hz : ‖coast z‖ = 1)
    (ho : ∀ j, ⟪coast (x j), coast z⟫_ℂ = 0)
    (hi : coast z ∉ Submodule.span ℂ (Set.range (coast ∘ x)))
    (he : ∀ j, coast (y j) = coast (x j))
    (h : ∀ j, ∃ a : c.J, y j = a • z + x j) :
    c.echo l R b v y = c.echo l R b v x := by
  classical
  have := hc.out.complete l
  let w := Option.elim' (0 : c.Mark κ) v
  let u := Option.elim' z x
  have hu : c.Free u := linearIndependent_option.mpr ⟨hx,hi⟩
  let H := Herm.square (coast z)
  have hp := D.pure R b hz
  have h₁ : dist ((D.bath b).plus H) 0 ^ 2 = 1 := by
    rw [← hp, c.echo_speed l R b _ (c.free_one hz)]; simp
  have h₂ : 1 ≤ pairing ((D.bath b).plus H) (c.echo l R b w u) := by
    rw [← hp]
    refine le_trans ?_ (c.echo_sub l R b _ _ (c.free_one hz) hu ?_)
    · simp
    · intro _
      exact ⟨Option.elim' 1 (fun _ ↦ 0), by simp [Fintype.sum_option, w, u]⟩

  have aux (t : m → c.StemVec ι) (ht : ∀ j, coast (t j) = coast (x j))
      (hh : ∀ j, ∃ a : c.J, t j = a • z + x j) :
      c.echo l R b v t =
        coneAdd (c.echo l R b w u) ((D.bath b).plus (-H)) := by
    have hf : c.Free t := by unfold Free; rwa [show coast ∘ t = coast ∘ x from funext ht]
    refine peel (D.line b H) h₁ ?_ h₂ ?_ (D.mirror R b v hf hz (by simp [ht, ho]))
    · rw [c.echo_speed _ _ _ _ hu, c.echo_speed _ _ _ _ hf]; simp
    · rw [c.echo_speed _ _ _ _ hf]
      refine c.echo_sub _ _ _ _ _ hf hu (fun j ↦ ?_)
      obtain ⟨a,ha⟩ := hh j
      exact ⟨Option.elim' a (fun k ↦ if j = k then 1 else 0),
        by apply Prod.ext <;> simp [Fintype.sum_option, w, u, ha, Prod.fst_sum, Prod.snd_sum]⟩
  exact (aux y he h).trans (aux x (fun _ ↦ rfl) (fun _ ↦ ⟨0,by simp⟩)).symm

private theorem tweak (hlt : Fintype.card m < Fintype.card ι)
    (hx : c.Free x) (he : ∀ j, coast (y j) = coast (x j))
    (j : m) (h : ∀ k, k ≠ j → y k = x k) :
    c.echo l R b v y = c.echo l R b v x := by
  classical
  have e : coast ∘ y = coast ∘ x := funext he
  have hy : c.Free y := by unfold Free; rwa [e]
  obtain ⟨u,hu,ho,hi⟩ := spare hx hlt
  let z := c.constant u
  have hz : coast z = u := rfl
  have hj : coast (y j - x j) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨a,w,ha,hw,hf⟩ := factor (z := y j - x j) (fun i ↦
    congrArg (fun v : Vec ι ↦ v i) hj)
  have hef : y j - x j = a • w := funext hf
  have hz' : coast (z + w) = u := by
    have : coast w = 0 := by ext i; exact hw i
    rw [map_add, hz, this, add_zero]
  let t := Function.update y j (a • z + y j)
  have ht (k) : coast (t k) = coast (y k) := by
    by_cases hk : k = j <;> simp [t,hk,coast_smul,ha]

  trans c.echo l R b v t
  · symm
    apply D.nudge R b v hy z hu (fun _ ↦ by rw [he, hz]; apply ho) (by rwa [e, hz]) ht
    intro k
    by_cases hk : k = j
    · exact ⟨a, by simp [t,hk]⟩
    · exact ⟨0, by simp [t,hk]⟩
  · apply D.nudge R b v hx (z+w) (by rwa [hz']) (by rwa [hz']) (by rwa [hz'])
      (fun _ ↦ (ht _).trans (he _))
    intro k
    by_cases hk : k = j
    · refine ⟨a,?_⟩
      subst k
      rw [smul_add, add_assoc, ← hef, sub_add_cancel]
      exact Function.update_self ..
    · exact ⟨0, by simp [t,hk,h k hk]⟩

theorem jitter (hlt : Fintype.card m < Fintype.card ι)
    (hx : c.Free x) (he : ∀ j, coast (y j) = coast (x j)) :
    c.echo l R b v y = c.echo l R b v x := by
  classical
  let z (s : Finset m) j := if j ∈ s then y j else x j
  have hz s j : coast (z s j) = coast (x j) := by unfold z; split; exact he _; rfl
  have step (s : Finset m) : c.echo l R b v (z s) = c.echo l R b v x := by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | @insert j s _ ih =>
      refine Eq.trans (D.tweak R b v hlt ?_ ?_ j ?_) ih
      · unfold Free; rwa [show coast ∘ z s = coast ∘ x from funext (hz _)]
      · intro k; rw [hz,hz]
      · intro k hk; simp [z,hk]
  simpa [z] using step Finset.univ

/-- Jitter in marker coefficients: to exhibit a subgraph we can use just
the standard part relation on auxiliary columns. -/
theorem fuzzy_sub [Fintype n] (hlt : Fintype.card m < Fintype.card ι)
    (hx : c.Free x) (w : n → c.Mark κ) {z : n → c.StemVec ι} (hz : c.Free z)
    (h : ∀ j, ∃ a : n → c.J, (∑ k, a k • w k) = v j ∧
      (∑ k, std (a k) • coast (z k)) = coast (x j)) :
    Fintype.card m ≤ pairing (c.echo l R b v x) (c.echo l R b w z) := by
  choose a ha hb using h
  let y j := ∑ k, a j k • z k
  have he j : coast (y j) = coast (x j) := by simp [y,coast_smul,hb]
  have hy : c.Free y := by unfold Free; rwa [show coast ∘ y = coast ∘ x from funext he]
  rw [← D.jitter R b v hlt hx he]
  exact c.echo_sub l R b v w hy hz fun j ↦
    ⟨a j, Prod.ext (by simp [Prod.fst_sum, ha]) (by simp [Prod.snd_sum, y])⟩


theorem fuzzy_eq (hlt : Fintype.card m < Fintype.card ι)
    (hx : c.Free x) (w : m → c.Mark κ)
    (h : ∀ j, ∃ a : m → c.J, (∑ k, a k • w k) = v j ∧
      (∀ k, k = j → std (a k) = 1) ∧ (∀ k, k ≠ j → std (a k) = 0)) :
    c.echo l R b v x = c.echo l R b w x := by
  have h₁ : Fintype.card m ≤ pairing (c.echo l R b v x) (c.echo l R b w x) := by
    refine D.fuzzy_sub R b v hlt hx w hx (fun j ↦ ?_)
    obtain ⟨a, ha, hj, hk⟩ := h j
    refine ⟨a,ha,?_⟩
    rw [Fintype.sum_eq_single j, hj j rfl, one_smul]
    exact fun _ g ↦ by rw [hk _ g, zero_smul]
  rw [pairing, c.echo_speed _ _ _ _ hx, c.echo_speed _ _ _ _ hx] at h₁
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm (by linarith only [h₁]) (sq_nonneg _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Fixture
