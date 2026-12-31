module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxUpper
public import OAI.NumberTheory.Langlands.PressureBook
import OAI.NumberTheory.Langlands.LatticeModifications.SimplexBasic

/-!
# Jets: a finite-ray cap estimate

Applied to array prices themselves. It controls the joins in the definition
of jet rank, even if one takes a sum first and only then intersects with the
test window. See the Local Rank supplement.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open Filter FieldSetup

variable {I : Type} {U : UFrame I}
variable {X : Type*} [Lattice X] [Ranked X] [Lowers X] [OrderBot X]

lemma take_le {S : I → Type} (D : OrderSheet U S X) (a : X) {ι : Type*}
    (s : Finset ι) (jobs : ι → Set (Σ i, S i)) (h : ι → ℝ)
    (hc : ∀ k ∈ s, D.surface.Covers a (U.sees (jobs k)) (fun _ => h k))
    (price : (Σ i, S i) → ℝ) (ok : D.Files price)
    (hp : ∀ᶠ x in U.sites S, 0 < price x → ∃ k ∈ s, x ∈ jobs k ∧ price x ≤ h k) :
    D.take price ≤ a := by
  classical
  induction s using Finset.induction_on generalizing price with
  | empty =>
    rw [ok.free]
    · exact bot_le
    · simpa using hp
  | @insert k s _ ih =>
    let t := {x | x ∈ jobs k ∧ 0 < price x ∧ price x ≤ h k}
    have hle := ok.take_union_le t tᶜ
    rw [Set.union_compl_self, Set.indicator_univ] at hle
    refine hle.trans (sup_le ?_ ?_)
    · have wt : D.writes t := ok.pos.subset (fun _ hx => hx.2.1)
      refine le_trans ?_ (OrderSheet.covers_sees.mp (hc k (Finset.mem_insert_self ..))
        wt (fun _ hx => hx.1))
      refine (ok.indicator _).take_mono (D.files_tab wt _) (.of_forall fun x => ?_)
      by_cases hx : x ∈ t
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        exact fun _ => hx.2.2
      · simp [hx]
    · refine ih (fun n hn => hc n (Finset.mem_insert_of_mem hn)) _ (ok.indicator _) ?_
      filter_upwards [hp] with x hxx
      by_cases hx : x ∈ tᶜ
      · rw [Set.indicator_of_mem hx]
        intro hx'
        obtain ⟨n, hn, hn', hn''⟩ := hxx hx'
        rcases Finset.mem_insert.mp hn with rfl | hn
        · exact (hx ⟨hn',hx',hn''⟩).elim
        exact ⟨n, hn, hn', hn''⟩
      · rw [Set.indicator_of_notMem hx]; simp

lemma clip_sum {ι : Type*} (f : ι → X) (s : Finset ι) (w : ℝ) :
    clip (s.sup f) ⊥ w ≤ ∑ i ∈ s, clip (f i) ⊥ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [clip_of_le]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add (le_refl _) ih)
    simpa using clip_sup (f i) (s.sup f) ⊥ ⊥ w

lemma simplexVol_scale {ι : Type} [Fintype ι] (z : ι → ℝ) {t j : ℝ}
    (ht : 0 < t) (hj : 0 < j) :
    simplexVol (t • z) (t*j) = simplexVol z j := by
  rw [simplexVol_of_pos _ (mul_pos ht hj), simplexVol_of_pos _ hj, mul_pow]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]
  rw [mul_div_assoc, mul_div_mul_left _ _ (by positivity)]

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {r : Station I l y} {A : Badges}

lemma endpoint_covers {Z : Finset ℕ} (D : OrderSheet U (r.poses A) X) (v : Viewport U)
    {ι : Type} [Fintype ι] (b : ι → Stand r.v Z)
    (hu : ∀ i, (b i).Upper r A v D.surface)
    {z : S.Pegboard Z → ℝ} (hz : ∀ i, z ∈ Crystal.wing (b i).cone)
    {j : ℝ} (times : Finset ℝ) (ht : ∀ t ∈ times, 0 < t)
    (price : (Σ i, r.poses A i) → ℝ) (ok : D.Files price)
    (hp : ∀ᶠ x in U.sites (r.poses A), 0 < price x →
      ∃ t ∈ times, ∃ i, x ∈ (b i).jobs r A v.width (t • z) ∧ price x ≤ t*j)
    {T : ℝ} (hT : 0 < T) (htT : ∀ t ∈ times, t ≤ T) :
    D.take price ≤ Finset.univ.sup (fun i => (b i).ask r A v D.surface (T • z) (T*j)) := by
  let endpoint i := (b i).ask r A v D.surface (T • z) (T*j)
  have zT i := (b i).goodCone.wing_smul hT (hz i)
  refine take_le _ _ (times ×ˢ Finset.univ)
    (fun (ti : ℝ × ι) => (b ti.2).jobs r A v.width (ti.1 • z)) (fun ti => ti.1 * j)
    ?_ _ ok ?_
  · rintro ⟨t,i⟩ hm
    have h := (Finset.mem_product.mp hm).1
    have forms := (hu i).forms ((b i).goodCone.wing_smul (ht t h) (hz i)) (t*j)
    refine forms.le_iff.mp (le_trans ?_ (Finset.le_sup (f := endpoint) (Finset.mem_univ i)))
    simpa only [smul_smul, ← mul_assoc, div_mul_cancel₀ _ hT.ne'] using
      ((hu i).gate (endpoint i)).radial (h := T*j) (zT i) (div_pos (ht t h) hT)
        ((div_le_one hT).mpr (htT _ h)) le_rfl
  · simpa using hp

/-- Upper cost on finite families of offers out on one ray. It is fine
to join contributions from several stands with shared arclength units;
we add their areas. -/
lemma cap_bound {Z : Finset ℕ} (D : OrderSheet U (r.poses A) X) (v : Viewport U)
    {ι : Type} [Fintype ι] (b : ι → Stand r.v Z)
    (hu : ∀ i, (b i).Upper r A v D.surface)
    {z : S.Pegboard Z → ℝ} (hz : ∀ i, z ∈ Crystal.wing (b i).cone)
    {j : ℝ} (hj : 0 < j) (times : Finset ℝ) (ht : ∀ t ∈ times, 0 < t)
    (price : (Σ i, r.poses A i) → ℝ) (ok : D.Files price)
    (hp : ∀ᶠ x in U.sites (r.poses A), 0 < price x →
      ∃ t ∈ times, ∃ i, x ∈ (b i).jobs r A v.width (t • z) ∧ price x ≤ t*j)
    {w : ℝ} (hw : 0 ≤ w) :
    rk (D.take price) - rk (D.take (fun x => price x - w)) ≤
      w * (r.s0.sigma A * (∑ i, (b i).area) * simplexVol z j) := by
  -- Choose a common terminal point on the ray.
  obtain ⟨T, hT, htT⟩ : ∃ T > (0 : ℝ), ∀ t ∈ times, t ≤ T := by
    obtain ⟨t, ht⟩ := times.bddAbove
    exact ⟨max 1 t, by positivity, fun _ h => (ht h).trans (le_max_right ..)⟩
  let endpoint i := (b i).ask r A v D.surface (T • z) (T*j)
  have zT i := (b i).goodCone.wing_smul hT (hz i)
  have le : D.take price ≤ Finset.univ.sup endpoint :=
    endpoint_covers D v b hu hz times ht _ ok hp hT htT
  rw [ok.take_sub hw]
  have e : clip (D.take price) ⊥ w =
      rk (D.take price) - rk (lower w (D.take price)) := by
    rw [clip_eq_gap, sup_bot_eq, gap_eq, sup_of_le_left (lower_le ..)]
  rw [← e]
  refine (clip_mono_left le _ _).trans ((clip_sum ..).trans ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have atT := (hu i).forms (zT i)
  unfold endpoint
  rw [clip_eq_gap, sup_bot_eq, ((atT _).lower hw).eq (atT _), ← simplexVol_scale z hT hj]
  exact (hu i).cost (zT i) _ _ hw

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
