module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fleck
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Portico
import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Grant
import OAI.NumberTheory.Langlands.LatticeModifications.LeaseMono
import OAI.NumberTheory.Langlands.Finset.Direct

/-!
# Unary jets on a plaque partition

At a fixed price, jets of the children of a partition span the parent,
in rank-metric units. This holds both on the generic fibre and at any
macro or long window.

Two ingredients:
* child-to-parent via deep delivery
* rank of child span is the sum: lease boxes independent by payment,
  so tube prefixes independent by delivery. Dimension in any raw span
  dominating those prefixes (in rank units) now suffices.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

open Filter _root_.Topology Anchor _root_.MeasureTheory
open scoped Ac

abbrev Blot.withMask (b : Blot S) (Ω : Plaque S) : Blot S := { b with mask := Ω }

abbrev Fleck.withMask {v : I → Venue l y} {x : ℕ}
    (f : Fleck v x) (Ω : Plaque S) : Fleck v x :=
  { f with blot := f.blot.withMask Ω }

lemma Blot.sum_area (b : Blot S) (π : Finpartition b.mask) :
    ∑ Ω ∈ π.parts, (b.withMask Ω).area = b.area :=
  (Jordan.maskAdd_real _).sum_parts π

lemma Blot.sum_rent (b : Blot S) (π : Finpartition b.mask) (u : ℝ) :
    ∑ Ω ∈ π.parts, (b.withMask Ω).rent u = b.rent u := by
  have : ∀ Ω, (b.withMask Ω).jac = b.jac := fun _ => rfl
  simp_rw [rent, this, ← Finset.sum_div, ← Finset.sum_mul, sum_area]

namespace Station

variable {x : ℕ} {r : Station I l y} {A : Badges} (f : Fleck r.v x)

lemma spot_part (π : Finpartition f.blot.mask) {i t} {P} (h : P ∈ r.spot A f i t) :
    ∃ Ω ∈ π.parts, P ∈ r.spot A (f.withMask Ω) i t := by
  rcases h with ⟨⟨hi,z,hz,hc,g,hg,hg'⟩,h⟩
  obtain ⟨Ω,hΩ,hΩ'⟩ := (Jordan.mem_part π hg).exists
  exact ⟨Ω,hΩ,⟨hi,z,hz,hc,g,hΩ',hg'⟩,h⟩

lemma spot_withMask_mono {Ω Δ : Plaque S} (h : Ω ≤ Δ) (i t) :
    r.spot A (f.withMask Ω) i t ⊆ r.spot A (f.withMask Δ) i t := by
  rintro P ⟨⟨hi,z,hz,hc,g,hg,hg'⟩,hP⟩
  exact ⟨⟨hi,z,hz,hc,g,h hg,hg'⟩,hP⟩

end Station
namespace Anchor

lemma shows_span {U : UFrame I} {S : Sound U} {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Tau (C i)] [Serre.Available.{0}]
    {X : ∀ i, C i} {α : Type*} {x : α → ∀ i, Sb (X i)} {a : α → S.Pic X}
    {s : Finset α} (h : ∀ b ∈ s, S.Shows (x b) (a b)) :
    S.Shows (fun i => s.sup (fun b => x b i)) (s.sup a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact S.shows_bot
  | insert b s hb ih =>
    simp only [Finset.sup_insert]
    apply (h b (Finset.mem_insert_self ..)).sup
    exact ih (fun e he => h e (Finset.mem_insert_of_mem he))

private lemma sees_union {U : UFrame I} {X : I → Type} {α : Type}
    (s : Finset α) (f : α → Set (Σ i, X i)) :
    U.sees (⋃ a ∈ s, f a) = ⋃ a ∈ s, U.sees (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ih]

variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]
variable {r : Station I l y} {A : Badges} {U : UFrame I}
  {x : ℕ} {f : Fleck r.v x}
  {c : Capsule C (r.poses A)} {hc : c.Valid U} {u a : ℝ}

structure Rent (hc : c.Valid U) (f : Fleck r.v x) (a u : ℝ)
    (J : Plaque S → ∀ i, Sb (gen _ (c.bundle i))) : Prop where
  price : u ∈ Set.Ioo 0 a
  settled {Ω : Plaque S} (h : Ω ≤ f.blot.mask) :
    (r.lease A (f.withMask Ω) c).Settled hc a
  jet {Ω : Plaque S} (h : Ω ≤ f.blot.mask) :
    (r.lease A (f.withMask Ω) c).job.JetCert U u (J Ω)

namespace Rent

open CategoryTheory.Langlands Langlands

variable {J : Plaque S → ∀ i, Sb (gen _ (c.bundle i))}
  (R : Rent hc f a u J)

include R

lemma rank {Ω} (hΩ : Ω ≤ f.blot.mask) :
    Tendsto (fun i => rk (J Ω i) / c.unit i) U.f
      (𝓝 (r.s0.sigma A * (f.blot.withMask Ω).rent u)) :=
  (R.jet hΩ).rank

lemma rankW {Ω} (hΩ : Ω ≤ f.blot.mask) {W : I → ℝ} (hw : ∀ᶠ i in U.f, 0 < W i) :
    Tendsto (fun i => rk (genRed (W i) (J Ω i)) / (c.unit i * W i)) U.f
      (𝓝 (r.s0.sigma A * (f.blot.withMask Ω).rent u)) :=
  tendsto_red_rk hw (R.rank hΩ)

lemma gap_limit [U.CI] {Ω Δ} (h : Ω ≤ Δ) (hΔ : Δ ≤ f.blot.mask) :
    Tendsto (fun i => gap (J Ω i) (J Δ i) / c.unit i) U.f (𝓝 0) := by
  refine (R.settled (h.trans hΔ)).gap_scaled R.price R.price.1
    (R.jet (h.trans hΔ)) (R.jet hΔ) (.of_forall fun i => .of_forall fun d => ?_)
  rw [div_self R.price.1.ne', one_mul]
  exact Station.spot_withMask_mono f h i d

variable (π : Finpartition f.blot.mask) {v : Viewport U}

private lemma boxes (hv : v.Macro) {d j} (hd : 0 < d) (hj : j ∈ Set.Ioo 0 a) :
    π.parts.SupIndep (fun Ω => (r.lease A (f.withMask Ω) c).box hc v d j) := by
  let L (Ω) := r.lease A (f.withMask Ω) c
  let b (Ω) := (L Ω).box hc v d j
  let m := f.blot.mask
  have paid {Ω} (h : Ω ≤ m) : (L Ω).Paid hc v d j :=
    (R.settled h).paid v hv hd hj
  have cov : (L m).sky v d ⊆ ⋃ Ω ∈ π.parts, (L Ω).sky v d := by
    unfold Lease.sky
    rw [← sees_union]
    apply U.sees_mono
    rintro ⟨i,P⟩ h
    obtain ⟨Ω,hΩ,hΩ'⟩ := Station.spot_part (A := A) f π h
    exact Set.mem_biUnion hΩ hΩ'
  have le : b m ≤ π.parts.sup b := by
    apply Surface.Forms.le (paid le_rfl).has
    intro x hx
    obtain ⟨Ω,hΩ,hΩ'⟩ := Set.mem_iUnion₂.mp (cov hx)
    exact (Surface.Forms.covers (paid (π.le hΩ)).has x hΩ').up (Finset.le_sup (f := b) hΩ)
  have len {Ω} (h : Ω ≤ m) :
      rk (b Ω) = d * (r.s0.sigma A * ((f.blot.withMask Ω).area * j ^ (S.clock.totalDim+1) /
        (S.clock.totalDim+1).factorial / f.blot.jac)) := by
    refine (paid h).len.trans ?_
    change d * (∫ x in (0 : ℝ)..j, r.s0.sigma A * (f.blot.withMask Ω).rent x) = _
    rw [intervalIntegral.integral_const_mul, Blot.integral_rent]; rfl
  apply Finset.supIndep_of_sum_le_rk_sup (by simp)
  refine le_trans ?_ (rk_mono le)
  change ∑ Ω ∈ π.parts, rk (b Ω) ≤ rk (b m)
  rw [Finset.sum_congr rfl (fun Ω h => len (π.le h)), len le_rfl, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul, Blot.sum_area]

variable [U.CI]

private lemma lower (hv : v.Macro) :
    ∃ t : I → ℝ, Tendsto t U.f (𝓝 (r.s0.sigma A * f.blot.rent u)) ∧
    ∀ᶠ i in U.f, t i ≤ rk (π.parts.sup (fun Ω => genRed (v.width i) (J Ω i))) /
      (c.unit i * v.width i) := by
  obtain ⟨j,huj,hja⟩ := exists_between R.price.2
  have hj : j ∈ Set.Ioo 0 a := ⟨R.price.1.trans huj,hja⟩
  let d := (j-u)⁻¹
  have hd : 0 < d := inv_pos.mpr (sub_pos.mpr huj)
  let τ (Ω) := (c.sound v).tube v.W (J Ω) 1
  have independent : π.parts.SupIndep τ := by
    refine (R.boxes π hv hd hj).mono (fun Ω h => ?_)
    have p := (R.settled (π.le h)).deliver hv hd hja R.price.1 huj.le (R.jet (π.le h))
    rw [show (j-u)*d = 1 from mul_inv_cancel₀ (sub_pos.mpr huj).ne'] at p
    exact p
  have rate {Ω} (h : Ω ∈ π.parts) :
      (c.sound v).Rate (J Ω) (r.s0.sigma A * (f.blot.withMask Ω).rent u) :=
    R.rank (π.le h)
  have len {Ω} (h : Ω ∈ π.parts) :
      rk (τ Ω) = r.s0.sigma A * (f.blot.withMask Ω).rent u := by
    rw [show rk (τ Ω) = _ from (rate h).length (v.wide 1), max_eq_left zero_le_one, one_mul]
  have rank : rk (π.parts.sup τ) = r.s0.sigma A * f.blot.rent u := by
    rw [independent.rk_sup (by simp), Finset.sum_congr rfl (fun Ω h => len h),
      ← Finset.mul_sum, Blot.sum_rent]
  have showspan := shows_span (s := π.parts) (a := τ) (fun Ω h => (rate h).shows v.W 1)
  rw [← rank]
  refine ⟨_, showspan.tendsto, ?_⟩
  filter_upwards [v.wide 1] with i hi
  rw [mul_one] at hi
  rw [mul_comm (c.unit i)]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (v.width_pos i).le (c.unit_pos i).le)
  refine le_trans (rk_mono ?_) (show rk ((up _ hi).push _) ≤ _ from (Langlands.len _).sb_push_le _ _)
  apply Finset.sup_le
  intro Ω h
  change genTail _ (v.width i * 1) _ ≤ _
  rw [mul_one, genTail_of_le hi]
  exact (up _ hi).push_mono (Finset.le_sup (f := fun Ω => genRed (v.width i) (J Ω i)) h)

lemma splitW {W : I → ℝ} (hw : ∃ b > 0, ∀ᶠ i in U.f, b ≤ W i) :
    Tendsto (fun i => rdist (genRed (W i) (J f.blot.mask i))
      (π.parts.sup (fun Ω => genRed (W i) (J Ω i))) / (c.unit i * W i)) U.f (𝓝 0) := by
  obtain ⟨b,hb,h⟩ := hw
  have w := h.mono (fun _ hi => hb.trans_le hi)
  let v := Viewport.ofWidth U (fun i => max (W i) b) (fun _ => hb.trans_le (le_max_right ..))
  have hv : v.Macro := ⟨b,hb,.of_forall (fun _ => le_max_right ..)⟩
  obtain ⟨t,ht,hlo⟩ := R.lower π hv
  refine tendsto_span_rdist (w.mono fun i hi => mul_nonneg (c.unit_pos i).le hi.le)
    (R.rankW le_rfl w) ?_ ht ?_
  · intro Ω hΩ
    exact tendsto_red_gap (.of_forall (fun i => (c.unit_pos i).le)) w
      (R.gap_limit (π.le hΩ) le_rfl)
  · filter_upwards [h, hlo] with i hi hti
    rwa [show v.width i = W i from max_eq_left hi] at hti

lemma split :
    Tendsto (fun i => rdist (J f.blot.mask i)
      (π.parts.sup (fun Ω => J Ω i)) / c.unit i) U.f (𝓝 0) := by
  have hv : (Viewport.one U).Macro := ⟨1,one_pos,.of_forall (fun _ => le_rfl)⟩
  obtain ⟨t,ht,hlo⟩ := R.lower π hv
  refine tendsto_span_rdist (.of_forall (fun i => (c.unit_pos i).le))
    (R.rank le_rfl) (fun _ h => R.gap_limit (π.le h) le_rfl) ht ?_
  filter_upwards [hlo] with i hi
  rw [show (Viewport.one U).width i = 1 from rfl, mul_one] at hi
  refine hi.trans (div_le_div_of_nonneg_right ?_ (c.unit_pos i).le)
  have h : π.parts.sup (fun Ω => genRed 1 (J Ω i)) ≤ genRed 1 (π.parts.sup (fun Ω => J Ω i)) :=
    Finset.sup_le (fun Ω h => genRed_mono _ (Finset.le_sup (f := fun Ω => J Ω i) h))
  refine (rk_mono h).trans_eq ?_
  rw [rk_genRed, max_eq_left zero_le_one, one_mul]

end Rent
end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
