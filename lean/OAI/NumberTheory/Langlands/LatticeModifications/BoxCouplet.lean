module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dyad
public import OAI.NumberTheory.Langlands.LatticeModifications.Lyre
public import OAI.NumberTheory.Langlands.LatticeModifications.PrefixContact
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxTip
import OAI.NumberTheory.Langlands.LatticeModifications.Quota

/-!
# Aggregate tiny losses across retained leaves

Workers are always tested for long contact (through relative duration `lg²`).
A small leak allowance `δ` at the scanner lets us handle slow chips with
uncontrolled speed separation rate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Filter
set_option autoImplicit false

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {p : Nat.Primes} {H δ : ℝ}

namespace Vox

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
  {D : Vox R p C} {m : Micro}

def InChord (D : Vox R p C)
    (x : Chip) {m : Micro} {j : m.Leaf}
    (X Y : h.Songs p m j) (H γ δ : ℝ) : Prop :=
  ∃ T > 0, H/T ≤ γ + δ + (m.lg^2)⁻¹ ∧ D.Chord x X Y T

lemma Chord.long {x} {j : m.Leaf} {X Y : h.Songs p m j} {T}
    (hc : D.Chord x X Y T) (hH : 0 < H) (ht : m.lg^2*H ≤ T) :
    D.InChord x X Y H 0 0 :=
  ⟨T, lt_of_lt_of_le (by positivity) ht, by
    simp only [zero_add]
    field_simp [show 0<T from lt_of_lt_of_le (by positivity) ht]
    rwa [mul_comm], hc⟩

lemma InChord.dyad {x} {j : m.Leaf} {X Y : h.Songs p m j}
    {s t γ}
    (hc : D.InChord x X Y H γ δ)
    (hr : D.RankLaw) (hd : D.ContactLaw)
    (hH : 0 < H) (hδ : 0 ≤ δ) (hs : s ≤ m.peak ^ 2)
    (hst : s - t = γ) :
    Dyad H (D.leaf x X s) (D.leaf x Y t)
      (m.tail * Real.exp (-s)) ((δ + 3/m.lg^2)*H) := by
  rcases hc with ⟨T,hT,h,hx,hy,hc⟩
  refine ⟨(hr.leaf_le ..).trans (m.leafTail_le _),
    (hd.drift hr hx hy hT hH hc hs t).trans ?_⟩
  rw [hst, mul_comm _ H, mul_comm H (m.tail * _), ← mul_assoc _ H]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ : max (H/T-γ) 0 ≤ δ + (m.lg ^ 2)⁻¹ := max_le (by linarith) (by positivity)
  have h₂ : m.peak⁻¹ ≤ (m.lg ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    have : m.lg ^ 2 ≤ m.nu := pow_le_pow_right₀ m.lg_gt.le (by decide)
    exact this.trans (le_mul_of_one_le_left m.nu_pos.le
      ((Real.one_lt_exp_iff.mpr zero_lt_one).trans m.gt).le)
  rw [div_eq_mul_inv (3:ℝ)]
  linarith

end Vox


variable [LocalCore C] [SemTensor C] [TailTensor C] [VelocityKit.{0}]
  [Subsingleton (Eval C)]

omit [VelocityKit] [GenericKit] in
private lemma chip_budget (m : Micro) (b : TrimBits) (hδ : 0 ≤ δ) (hH : 0 < H) :
    ∑ j ∈ b.leaves m, (m.fee δ j + 3/m.lg^2)*H ≤ (δ + 9/m.lg)*H := by
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hH.le
  · have (j : m.Leaf) : m.fee δ j = if j = none then δ else 0 := by
      cases j <;> simp [Micro.fee]
    simp_rw [this]
    rw [Finset.sum_ite_eq']
    split <;> simp [hδ]
  · have hm : ((b.leaves m).card : ℝ) ≤ 3*m.lg :=
      (Nat.cast_le.mpr (Finset.card_le_univ _)).trans m.card_leaf_le
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 3/m.lg^2)).trans_eq ?_
    field_simp
    ring

namespace Vocalist

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
  (q : Vocalist R p C)

lemma chip_dyad {x} {m : Micro} {X Y : ∀ j, h.Songs p m j}
    {s t γ}
    (hr : q.vox.RankLaw) (hd : q.vox.ContactLaw)
    (hH : 0 < H) (hδ : 0 ≤ δ) (hs : s ≤ m.peak ^ 2) (hst : s - t = γ)
    (hc : ∀ j, q.vox.InChord x (X j) (Y j) H (m.fee γ j) (m.fee δ j))

    (b : TrimBits) :
    Dyad H (q.vox.chip x b X s) (q.vox.chip x b Y t) (b.quota m s)
      ((δ + 9/m.lg)*H) := by
  rw [b.quota_eq, ← Finset.prod_attach]
  apply Dyad.weaken _ (chip_budget m b hδ hH)
  rw [← Finset.sum_attach]
  apply Dyad.weave q hr
  rintro ⟨j,_⟩
  exact (hc j).dyad hr hd hH
    (by cases j <;> simp [Micro.fee,hδ])
    (by cases j <;> simp [Micro.fee,hs, sq_nonneg])
    (by cases j <;> simp [Micro.fee,hst])

end Vocalist


namespace Station
open _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {r : Station I l y} {A : Badges} {i : I} {ε : ℝ} {g : Badge → ℝ}

/-- Ready for a chord test with scanner leak δ. -/
structure Lyric (r : Station I l y) (A : Badges) (i : I) (δ ε : ℝ) : Prop where
  nonneg : 0 ≤ δ
  high (b : A) : (r.s i).score b ≤ (r.micro i b).peak ^ 2
  small : ∑ b : A, (δ + 9/(r.micro i b).lg) ≤ ε

omit [VelocityKit] [GenericKit] in
lemma Valid.lyric (h : r.Valid U A) (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ i in U.f, r.Lyric A i δ ε := by
  let δ := ε / (Fintype.card A + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hb (b : A) := h.flight.big b b.2
  have hs : Tendsto (fun i => ∑ b : A, (δ + 9/(r.micro i b).lg)) U.f (𝓝 (∑ _b : A, δ)) :=
    tendsto_finsetSum _ fun b _ => by
      simpa using (tendsto_const_nhds (x := δ)).add
        ((tendsto_const_nhds (x := (9:ℝ))).div_atTop (hb b).lg)
  have he' : ∑ _b : A, δ < ε := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold δ
    field_simp
    linarith

  refine ⟨δ,hδ,?_⟩
  have hk (b : A) : ∀ᶠ i in U.f, (r.s i).score b ≤ (r.micro i b).peak ^ 2 := by
    have big : Tendsto (fun i => (r.micro i b).M) U.f atTop := hb b
    filter_upwards [big.eventually (eventually_ge_atTop (r.s0.score b+1)),
      (h.s.score b b.2).eventually (ge_mem_nhds (lt_add_one _))] with i ha hb
    let m := r.micro i b
    have : m.M ≤ m.peak :=
      le_mul_of_one_le_right m.M_pos.le (one_le_pow₀ m.lg_gt.le)
    exact ((hb.trans ha).trans this).trans (le_self_pow₀
      (le_trans (by norm_num) m.two_le_peak) (by decide))
  filter_upwards [hs.eventually (ge_mem_nhds he'), eventually_all.mpr hk] with i hi hi'
  exact ⟨hδ.le,hi',hi⟩

def FairChord (r : Station I l y) (A : Badges) (i : I) (D : Vox R p C)
    (X Y : r.poses A i) (H : ℝ) (g : Badge → ℝ) (δ : ℝ) : Prop :=
  ∀ b : A, ∀ j,
    D.InChord (r.x b) (r.joints A i X b j) (r.joints A i Y b j)
      H ((r.micro i b).fee (g b) j) ((r.micro i b).fee δ j)

set_option backward.isDefEq.respectTransparency.types false in
lemma Lyric.dyad (h : r.Lyric A i δ ε)
    (q : Vocalist R p C)
    (hr : q.vox.RankLaw) (hd : q.vox.ContactLaw)
    (hH : 0 < H) {X Y : r.poses A i}
    (hc : r.FairChord A i q.vox X Y H g δ)
    (P : Reserve) :

    Dyad H (r.cut q.vox P A i X) ((r.tip g).cut q.vox P A i Y)
      (r.quota P A i) (ε*H) := by
  rw [cut_chip, cut_chip]
  apply Dyad.weaken _ (mul_le_mul_of_nonneg_right h.small hH.le)
  rw [Finset.sum_mul]
  refine Dyad.weave q hr (r.hooks R P A i) (fun b => ?_)
  exact q.chip_dyad hr hd hH h.nonneg (h.high b)
    (sub_sub_cancel _ _) (hc b) _

omit [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] [VelocityKit] in
lemma cut_tip_zero (D : Vox R p C) (P : Reserve) (Y : r.poses A i) :
    (r.tip 0).cut D P A i Y = r.cut D P A i Y := by
  change D.panelCut _ _ _ ((r.s i).tip 0) _ _ = _
  rw [Schedule.tip_zero]
  rfl

omit [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] [VelocityKit] in
lemma Unison.fair {D : Vox R p C} {X Y : r.poses A i}
    (hu : r.Unison A i D X Y H) (hH : 0 < H) (hδ : 0 ≤ δ) :
    r.FairChord A i D X Y H 0 δ := by
  intro b j
  obtain ⟨_,ht,hxy⟩ := hu b j
  obtain ⟨T,hT,h,hxy⟩ := hxy.long hH ht
  refine ⟨T,hT,h.trans ?_,hxy⟩
  cases j <;> simp [Micro.fee,hδ]

end Station
end OAI.NumberTheory.Langlands.LatticeModifications

