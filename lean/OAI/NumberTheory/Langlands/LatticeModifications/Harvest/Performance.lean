module

public import OAI.NumberTheory.Langlands.LatticeModifications.Harvest.Libretto
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Performing a libretto

Extract an era. We use a second coordinate to keep season
conditions honest. For any fixed libretto accuracy the trials can
be taken arbitrarily deep, the season held fixed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Harvest

open Filter
open scoped _root_.Topology

abbrev Frame := UFrame.omega.prod UFrame.omega

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {v : I → Venue l y} {Z : Finset ℕ} {M : Type*} {K : Type*} {L : K → Type*}
  [∀ k, Lattice (L k)] [∀ k, Ranked (L k)]
  [∀ k, Lowers (L k)] [∀ k, OrderBot (L k)] [∀ k, RankCC (L k)]
  (s : Score v Z M K L)
  (e : Era v Z (ℕ × ℕ))
  (site : ∀ j, (e.batch j).ι → M)

/-- Lag-stage join; shift parameter p. Matches `receipts ... (H+t*p)`. -/
def chord (k : K) (j : ℕ × ℕ) (t b : ℝ) : L k :=
  Finset.univ.sup fun i =>
    s.D k ((e.batch j).stand i) (e.R j) t (s.H + t*b + s.fee k (site j i))


structure Performance (n : ℕ → ℕ) (w : ℝ) : Prop where
  framed : e.Framed Frame w
  budget : w ≤ s.budget
  band j i : s.band (n j.1) ((e.batch j).stand i) (site j i)
  deep j (G : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, G ≤ e.R (j,l) ∧ ∀ i z,
      ‖(((e.batch (j,l)).stand i).atSlot z).base‖ ≤ ε * e.R (j,l)
  support k : ∃ᶠ t in 𝓝[>] 0,
    ∀ᶠ j in Frame.f, chord s e site k j t 0 ≤ s.hi k
  detect k b : s.ap k < b →
    ∃ᶠ t in 𝓝[>] 0,
      Tendsto (fun j => gap (s.hi k) (s.dust k ⊔ chord s e site k j t b))
        Frame.f (𝓝 0)

variable {s e site}

open scoped RankMetric in
private lemma finite_lag {α : Type*} [Lattice α] [Ranked α] [OrderBot α] [RankCC α]
    {ι : Type} (D : ι → α) (a b : α) (bdd : ∃ x, ∀ i, D i ≤ x)
    (ε : ℝ) (hε : 0 < ε)
    (lag : ∀ x, (∀ i, D i ≤ x) → gap a (b ⊔ x) ≤ ε) :
    ∀ᶠ A : Finset ι in atTop, gap a (b ⊔ A.sup D) ≤ 2*ε := by
  let := Ranked.metricSpace α
  let d (A : Finset ι) := A.sup D
  have bm : BddAbove (Set.range d) := by
    obtain ⟨x,h⟩ := bdd
    exact ⟨x, by rintro _ ⟨A,rfl⟩; exact Finset.sup_le (fun i _ => h i)⟩
  obtain ⟨x,h⟩ := Ranked.exists_isLUB _ (Set.range_nonempty d) bm
  have hx := lag x fun i => le_trans (show D i ≤ d {i} by simp [d])
    (h.1 (Set.mem_range_self _))
  have hd : Tendsto d atTop (𝓝 x) :=
    tendsto_atTop_isLUB (fun _ _ l => Finset.sup_mono l) h
  have g : Tendsto (fun A => gap a (b ⊔ d A)) atTop (𝓝 (gap a (b ⊔ x))) :=
    continuous_gap.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.sup_nhds hd))
  exact g.eventually (ge_mem_nhds (by linarith : gap a (b ⊔ x) < 2*ε))


private def u (m : ℕ) : ℝ := 1 / (m + 1 : ℝ)

private lemma up (m : ℕ) : 0 < u m := by unfold u; positivity

private lemma ua : Antitone u := by
  intro m n h
  unfold u
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (by exact_mod_cast h) _)

private lemma us (m) : u m ≤ 1 := (ua (Nat.zero_le m)).trans (by norm_num [u])

private lemma uz : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private lemma zright : Tendsto u atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨uz, .of_forall up⟩

private lemma truncate [Finite K] (ss : s.Sound)
    {m n l : ℕ} {a : Manifest v Z M} (ha : s.Fit (u m) n (u l) a) :
    ∃ A : Finset a.ι, ∀ k, ∀ r : Fin (m+1),
      gap (lower (u m) (s.hi k)) (s.dust k ⊔
        (A.sup fun i => s.D k (a.stand i) a.R (u r)
          (s.H + u r * (s.ap k + u m) + s.fee k (a.site i)))) ≤ 2 * u m := by
  have rp := (inv_pos.mpr (up l)).trans_le ha.size
  apply Eventually.exists (f := atTop)
  rw [eventually_all]
  intro k
  rw [eventually_all]
  intro r
  have rm : r.val ≤ m := Nat.lt_succ_iff.mp r.isLt
  obtain ⟨x,b⟩ := ss.bound k _ _ (s.H + u r * (s.ap k + u m)) rp (up r)
  exact finite_lag _ _ _ ⟨x, fun i => b _ _ _ (ha.band i)⟩ _ (up m)
    (ha.lag _ _ (ua rm) (us r))


private lemma frequent {P : ℝ → Prop} (h : ∀ m, P (u m)) : ∃ᶠ t in 𝓝[>] 0, P t := by
  intro hn
  obtain ⟨m,n⟩ := (zright.eventually hn).exists
  exact n (h m)

omit [∀ k, RankCC (L k)] in
private theorem perform_of_steps
    (ss : s.Sound) {n : ℕ → ℕ}
    (band : ∀ (j : ℕ × ℕ) i, s.band (n j.1) ((e.batch j).stand i) (site j i))
    (deep : ∀ j (G ε : ℝ), 0 < ε →
      ∀ᶠ l : ℕ in atTop, G ≤ e.R (j,l) ∧ ∀ i z,
        ‖(((e.batch (j,l)).stand i).atSlot z).base‖ ≤ ε * e.R (j,l))
    (cone : Crystal.GoodCone e.cone)
    (same : ∀ j i, ((e.batch j).stand i).cone = e.cone)
    (area : ∀ j, e.omega j ≤ s.budget + u j.1)
    (sup : ∀ (j : ℕ × ℕ) k m, m ≤ j.1 → chord s e site k j (u m) 0 ≤ s.hi k)
    (lag : ∀ (j : ℕ × ℕ) k m, m ≤ j.1 →
      gap (lower (u j.1) (s.hi k))
        (s.dust k ⊔ chord s e site k j (u m) (s.ap k + u j.1)) ≤ 2 * u j.1) :
    ∃ w, Performance s e site n w := by
  have ub (j) : e.omega j ∈ Set.Icc 0 (s.budget + 1) :=
    ⟨e.omega_nonneg _, (area j).trans (by gcongr; exact us _)⟩
  have lim : ∃ w, Tendsto e.omega Frame.f (𝓝 w) := by
    obtain ⟨w, -, hw⟩ := (isCompact_Icc (a := 0) (b := s.budget + 1)).ultrafilter_le_nhds'
      (Frame.ultra.map e.omega) (show ∀ᶠ j in Frame.f, _ from .of_forall ub)
    exact ⟨w, hw⟩
  obtain ⟨w, hw⟩ := lim
  have fst : Tendsto Prod.fst Frame.f atTop :=
    (UFrame.prodFst _ _).tendsto.mono_right UFrame.omega_le_atTop
  have z := uz.comp fst
  refine ⟨w, ⟨hw, cone, .of_forall same, ?_⟩, ?_, band, deep, ?_, ?_⟩
  · intro ε hε
    exact (UFrame.eventually_prod _).mpr (.of_forall fun j =>
      (deep j 0 ε hε).mono (fun _ h => h.2) |>.filter_mono UFrame.omega_le_atTop)
  · have z' := z.const_add s.budget
    rw [add_zero] at z'
    exact le_of_tendsto_of_tendsto' hw z' area
  · intro k
    exact frequent fun m => (fst.eventually (eventually_ge_atTop m)).mono (fun j => sup j k m)
  · intro k b hb
    refine frequent fun m => ?_
    have zu : Tendsto (fun j : ℕ × ℕ => gap (s.hi k) (lower (u j.1) (s.hi k)) + 2 * u j.1)
        Frame.f (𝓝 0) := by
      simpa only [mul_zero, add_zero, Function.comp_apply] using ((ss.regular k).comp (zright.comp fst)).add (z.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds zu
      (.of_forall fun j => gap_nonneg ..) ?_
    have high : ∀ᶠ j in Frame.f, s.ap k + u j.1 ≤ b :=
      (z.const_add (s.ap k)).eventually (ge_mem_nhds (by simpa using hb))
    filter_upwards [high, fst.eventually (eventually_ge_atTop m)] with j hj hm
    have grow : chord s e site k j (u m) (s.ap k + u j.1) ≤ chord s e site k j (u m) b := by
      refine Finset.sup_mono_fun (fun i _ => ?_)
      apply ss.mono _ _ _ (band j i) k _ _ (e.R_pos j) (up m)
      have := (up m).le
      gcongr
    apply (gap_triangle _ (lower (u j.1) (s.hi k)) _).trans
    apply add_le_add le_rfl
    apply (gap_triangle _ (s.dust k ⊔ chord s e site k j (u m) (s.ap k + u j.1)) _).trans
    rw [gap_eq_zero.mpr (sup_le_sup_left grow (s.dust k)), add_zero]
    exact lag j k m hm

theorem Score.Libretto.perform [Finite K] (lib : s.Libretto) (ss : s.Sound)
    {cone} (gc : Crystal.GoodCone cone)
    (common : ∀ n B m, s.band n B m → B.cone = cone) :
    ∃ e site n w, Performance s e site n w ∧ e.cone = cone := by
  choose n hn using fun j => lib _ (up j) (us j)
  choose a ha using fun j : ℕ × ℕ => hn j.1 _ (up j.2)
  choose A hA using fun j => truncate ss (ha j)
  let e : Era v Z (ℕ × ℕ) :=
    { cone := cone
      R := fun j => (a j).R
      R_pos := fun j => (inv_pos.mpr (up j.2)).trans_le (ha j).size
      batch := fun j => { ι := {i // i ∈ A j}, stand := fun i => (a j).stand i.1 } }
  let site (j) (i : (e.batch j).ι) := (a j).site i.1
  suffices h : ∃ w, Performance s e site n w from
    let ⟨w,p⟩ := h
    ⟨_, _, _, w, p, rfl⟩
  refine perform_of_steps ss (fun j i => (ha j).band i.1) ?_ gc
    (fun j i => common _ _ _ ((ha j).band i.1)) ?_ ?_ ?_
  · intro j G ε he
    have zi : Tendsto (fun m => (u m)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp zright
    filter_upwards [zi.eventually (eventually_ge_atTop G), uz.eventually (ge_mem_nhds he)]
      with m gm em
    exact ⟨gm.trans (ha (j,m)).size,
      fun i z => ((ha (j,m)).base i.1 z).trans
      (mul_le_mul_of_nonneg_right em (e.R_pos _).le)⟩
  · intro j
    apply (div_le_iff₀ (pow_pos (e.R_pos _) _)).mpr
    have area : (e.batch j).area = ∑ i ∈ A j, ((a j).stand i).area :=
      Finset.sum_attach (A j) (fun i => ((a j).stand i).area)
    rw [area]
    exact (ha j).area _
  · intro j k m hm
    refine Finset.sup_le (fun i _ => ?_)
    rw [mul_zero, add_zero]
    exact (ha j).support k _ (ua hm) (us _) i.1
  · intro j k m hm
    let d (i) := s.D k ((a j).stand i) (a j).R (u m)
      (s.H + u m * (s.ap k + u j.1) + s.fee k ((a j).site i))
    have strum : chord s e site k j (u m) (s.ap k + u j.1) = (A j).sup d :=
      Finset.sup_attach (A j) d
    rw [strum]
    exact hA j k ⟨m, Nat.lt_succ_of_le hm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Harvest
