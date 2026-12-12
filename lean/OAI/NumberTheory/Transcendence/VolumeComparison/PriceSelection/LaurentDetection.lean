module

public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.TorusInterpolation
import OAI.NumberTheory.Transcendence.Geo.QC.Annulus
import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import all OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.PolydiscPeaks
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Scalar Laurent detection

Either all phases archimedean, or rich residue grids nonarchimedean,
suffices to detect coefficient sizes even for arbitrary absolutely
summable Fourier expansions. Imports all of Gauss privately to reuse
its `detector` lemma. Archimedean proof adapts
Geo.QC.Series (`sum_orbit`, `coeff_total`).
Residue grid Nullstellensatz step cf. Shared.Grid.Mv,
PeriodRelations PSA MvGood (grid vanishing argument).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open Puiseux Filter
open Arith.Local IsLocalRing

variable {K J : Type} [NormedField K] [Fintype J]

@[expose] public def torus (J K : Type) [NormedField K] : Set (J → K) :=
  {u | ∀ j, ‖u j‖ = 1}

@[expose] public def photo (c : (J → ℤ) → K) (u : J → K) : K :=
  ∑' i, c i * mon u i

public structure Sees (S : Set (J → K)) : Prop where
  unit : S ⊆ torus J K
  detect {c : (J → ℤ) → K} (hc : Summable fun i => ‖c i‖) {r}
    (h : ∀ u ∈ S, ‖photo c u‖ ≤ r) :
    (∀ i, ‖c i‖ ≤ r) ∧ (∀ u ∈ torus J K, ‖photo c u‖ ≤ r)

public lemma mon_light {u : J → K} (hu : u ∈ torus J K) (i : J → ℤ) :
    ‖mon u i‖ = 1 := by
  simp [mon, norm_prod, show ∀ j, _ from hu]

public lemma photo_spots {c : (J → ℤ) → K} (hc : Summable fun i => ‖c i‖)
    {u} (hu : u ∈ torus J K) :
    Summable fun i => ‖c i * mon u i‖ := by
  simpa [mon_light hu]

open QC.Laurent UnitAddTorus in
public lemma eyes_arch : Sees (torus J ℂ) where
  unit := .rfl
  detect {c} hc {r} h := by
    have s : Summable fun i => c i • mFourier i := by
      apply Summable.of_norm
      simpa [norm_smul, mFourier_norm]
    let f := ∑' i, c i • mFourier i
    have low (t) : ‖f t‖ ≤ r := by
      have hf : f t = photo c (rot t) := by
        rw [show f t = _ from ((ContinuousMap.evalCLM ℂ t).hasSum s.hasSum).tsum_eq.symm]
        simp [photo, wave, mon, mono]
      rw [hf]
      exact h _ (fun j => by simp [rot])
    refine ⟨fun i => ?_, h⟩
    have hcoef : coeffMap i f = c i := by
      rw [show coeffMap i f = _ from ((coeffMap i).hasSum s.hasSum).tsum_eq.symm,
        tsum_eq_single i]
      · simp [coeff_wave]
      · intro j hne
        simp [coeff_wave, Ne.symm hne]
    rw [← hcoef]
    exact coeff_bound _ _ _ low

/-! ## Rich grids -/

public structure Rich (S : Set (J → K)) : Prop where
  unit : S ⊆ torus J K
  grid (n : ℕ) (hn : 0 < n) :
    ∃ x : J → Fin n → K, (∀ j i, ‖x j i‖ = 1) ∧
    (∀ j, Pairwise fun i i' => ‖x j i - x j i'‖ = 1) ∧
    ∀ a : J → Fin n, (fun j => x j (a j)) ∈ S

open _root_.MvPolynomial
variable {S : Set (J → K)} [IsUltrametricDist K]

private lemma find_peak (hS : Rich S) (P : MvPolynomial J K) :
    ∃ u ∈ S, ∀ d, ‖P.coeff d‖ ≤ ‖MvPolynomial.eval u P‖ := by
  classical
  obtain ⟨R, hR, hw⟩ := OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.detector P
  obtain ⟨z, hz, hd, grid⟩ := hS.grid (R.totalDegree+1) (Nat.succ_pos _)
  let z' (j) (i) : integers K := ⟨z j i, (hz j i).le⟩
  let node (j : J) (i) := residue _ (z' j i)
  have inj (j : J) : Function.Injective (node j) := by
    intro i i' e
    replace e : ‖z j i - z j i'‖ < 1 := residue_eq_iff_norm.mp e
    by_contra h
    exact e.ne (hd j h)
  by_contra! hn
  refine hR (eq_zero_of_eval_zero_at_prod_finset _
    (fun j => Finset.univ.image (node j)) ?_ ?_)
  · intro j
    rw [Finset.card_image_of_injective _ (inj j), Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree _ _)
  intro y hy
  simp only [Finset.mem_image] at hy
  choose a _ ha using hy
  change ∀ j, node j (a j) = y j at ha
  rw [← _root_.funext ha]
  by_contra h
  obtain ⟨d, hd'⟩ := hn _ (grid a)
  exact hd'.not_ge ((hw (fun j => z' j (a j)) h).1 d)

private lemma peak (hS : Rich S) (c : (J → ℤ) → K) (s : Finset (J → ℤ)) :
    ∃ u ∈ S, ∀ i ∈ s, ‖c i‖ ≤ ‖∑ i ∈ s, c i * mon u i‖ := by
  classical
  obtain ⟨d, hd⟩ := s.bddBelow
  let e (i : J → ℤ) : J →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (i j - d j).toNat
  have key (i) (hi : i ∈ s) (j) : (e i j : ℤ) + d j = i j := by
    change ((i j - d j).toNat : ℤ) + _ = _
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hd hi j)), sub_add_cancel]
  let P := ∑ i ∈ s, monomial (e i) (c i)
  obtain ⟨u, hu, hit⟩ := find_peak hS P
  have eq : MvPolynomial.eval u P * mon u d = ∑ i ∈ s, c i * mon u i := by
    dsimp only [P]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eval_monomial, mul_assoc, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      mon, mon, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have nz : u j ≠ 0 := norm_ne_zero_iff.mp ((hS.unit hu j).symm ▸ one_ne_zero)
    rw [← zpow_natCast, ← zpow_add₀ nz, key i hi]
  refine ⟨u, hu, fun i hi => ?_⟩
  rw [← eq, norm_mul, mon_light (hS.unit hu), mul_one]
  have val : P.coeff (e i) = c i := by
    dsimp only [P]
    rw [coeff_sum, Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro k hk hne
      rw [coeff_monomial, ite_eq_right]
      intro he
      exact hne (_root_.funext fun j => by rw [← key k hk, ← key i hi, he])
  rw [← val]
  exact hit (e i)

public lemma Rich.sees [CompleteSpace K] (hS : Rich S) : Sees S where
  unit := hS.unit
  detect {c} hc {r} h := by
    classical
    have claim (i) : ‖c i‖ ≤ r := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨s, hs, tail⟩ :=
        ((eventually_ge_atTop ({i} : Finset _)).and
          ((tendsto_tsum_compl_atTop_zero (fun j => ‖c j‖)).eventually_lt_const hε)).exists
      obtain ⟨u, hu, hit⟩ := peak hS c s
      apply (hit i (hs (Finset.mem_singleton_self i))).trans
      have hm := photo_spots hc (hS.unit hu)
      rw [eq_sub_of_add_eq (hm.of_norm.sum_add_tsum_subtype_compl s)]
      refine (norm_sub_le ..).trans (add_le_add (h u hu) ?_)
      refine (norm_tsum_le_tsum_norm (hm.subtype _)).trans ?_
      simpa [mon_light (hS.unit hu)] using tail.le
    refine ⟨claim, fun u hu => ?_⟩
    refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun i => ?_)
    rw [norm_mul, mon_light hu, mul_one]
    exact claim i

/-! ## Residue supply -/

private lemma separated (x y : integers K) :
    ‖(x:K) - y‖ = 1 ↔ residue _ x ≠ residue _ y := by
  rw [Ne, residue_eq_iff_norm, not_lt]
  exact (eq_comm.trans (le_antisymm_iff.trans
    (and_iff_left (show ‖x - y‖ ≤ 1 from (x-y).property))))

variable {p : ℕ} [Fact p.Prime]

public lemma Spur_nonempty (p : ℕ) [Fact p.Prime] : Nonempty (Spur p) := by
  let x := Infinite.natEmbedding (res ℂ_[p])
  choose y hy using fun i => residue_surjective (x (i+1)-x 0)
  refine ⟨⟨fun i => y i, fun i => ?_, fun i j hne => ?_, hyperfilter ℕ,
    hyperfilter_le_cofinite⟩⟩
  · simpa using (separated (y i) 0).mpr (by
      rw [map_zero, hy]
      exact sub_ne_zero.mpr (x.injective.ne (Nat.succ_ne_zero _)))
  · exact (separated ..).mpr (by simpa [hy, x.injective.eq_iff])

private lemma colors {R : Type} [Field R] (n : ℕ+) :
    ∃ (C : Type) (_ : Finite C) (col : {x : R // x ≠ 0} → C),
      ∀ x y, col x = col y → (x.val : R) ^ (n : ℕ) = y.val ^ (n : ℕ) → x.val = y.val := by
  classical
  let C := (Polynomial.nthRoots n.val (1:R)).toFinset
  let sec := Function.invFun (fun x : R => x ^ n.val)
  have ok (x : R) : (sec (x ^ n.val)) ^ n.val = x ^ n.val :=
    Function.invFun_eq (f := fun x : R => x ^ n.val) ⟨x, rfl⟩
  have hx (x : {x : R // x ≠ 0}) : x.val / sec (x.val ^ n.val) ∈ C := by
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots n.pos, div_pow,
      ok, div_self (pow_ne_zero _ x.property)]
  refine ⟨C, inferInstance, fun x => ⟨_, hx x⟩, fun x y e hp => ?_⟩
  replace e : x.val / sec (x.val ^ n.val) = y.val / sec (y.val ^ n.val) := congrArg Subtype.val e
  have hn : sec (y.val ^ n.val) ≠ 0 := by
    intro h
    exact pow_ne_zero n.val y.property (by
      calc
        _ = sec (y.val ^ n.val) ^ n.val := (ok _).symm
        _ = 0 := by rw [h, zero_pow n.pos.ne'])
  rwa [hp, div_left_inj' hn] at e

/-- The partition argument. -/
public lemma Spur.swatch (s : Spur p) (n : ℕ+) :
    ∃ (C : Type) (_ : Finite C) (color : ℕ → C),
      (∃ c, ∀ᶠ i in s.marg, color i = c) ∧
      Pairwise (fun i j => color i = color j →
        ‖s.seq i ^ n.val - s.seq j ^ n.val‖ = 1) := by
  let x (i) : integers ℂ_[p] := ⟨s.seq i, (s.unit i).le⟩
  have nz (i) : residue _ (x i) ≠ 0 := by
    rw [Ne, residue_eq_zero_iff_norm, not_lt]
    exact (s.unit i).ge
  let y (i) : {x : res ℂ_[p] // x ≠ 0} := ⟨_, nz i⟩
  obtain ⟨C,_,color,hc⟩ := colors (R := res ℂ_[p]) n
  refine ⟨C, inferInstance, fun i => color (y i),
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_,rfl⟩),
    fun i j hij e => ?_⟩
  refine (separated (x i ^ n.val) (x j ^ n.val)).mpr ?_
  rw [map_pow, map_pow]
  exact fun hp => ((separated (x i) (x j)).mp (s.distinct hij)) (hc _ _ e hp)

/-! ## Grid extraction

Cf./adapts PadicSchanuel.Laurent.LocalInterpolation, here for given iterates, with powers. -/

private lemma Spur.hunt (s : Spur p) (e : ℕ+) (n : ℕ) {P : ℕ → Prop}
    (h : ∀ᶠ i in s.marg, P i) :
    ∃ a : Fin n → ℕ, (∀ i, P (a i)) ∧ Pairwise fun i j =>
      ‖s.seq (a i) ^ e.val - s.seq (a j) ^ e.val‖ = 1 := by
  obtain ⟨_, _, col, ⟨w, hw⟩, key⟩ := s.swatch e
  let g := {i | P i ∧ col i = w}
  have big : g.Infinite := by
    intro small
    have h' : ∀ᶠ i in s.marg, i ∉ g := s.free (by simpa using small : gᶜ ∈ cofinite)
    obtain ⟨_, k, nk⟩ := ((h.and hw).and h').exists
    exact nk k
  let a := big.natEmbedding g
  exact ⟨fun i => (a i).1, fun i => (a i).2.1, fun i j hij =>
    key (Subtype.val_injective.ne (a.injective.ne (Fin.val_injective.ne hij)))
      ((a i).2.2.trans (a j).2.2.symm)⟩

private lemma jet_grid (s : ℕ → Spur p) (n b : ℕ) (e : Fin b → ℕ+)
    (P : (Fin b → ℕ) → Prop) (h : ∀ᶠ x in spurUF s b, P x) :
    ∃ a : Fin b → Fin n → ℕ, (∀ i : Fin b → Fin n, P fun j => a j (i j)) ∧
      ∀ j : Fin b, Pairwise fun i l =>
        ‖(s j).seq (a j i) ^ (e j).val - (s j).seq (a j l) ^ (e j).val‖ = 1 := by
  induction b with
  | zero =>
    obtain ⟨x,hx⟩ := h.exists
    exact ⟨fun j _ => x j, fun _ => hx, fun j => Fin.elim0 j⟩
  | succ b ih =>
    change ∀ᶠ x in spurUF s b, ∀ᶠ y in (s b).marg, P (Fin.snoc x y) at h
    obtain ⟨a,ha,hg⟩ := ih (e ∘ Fin.castSucc) _ h
    obtain ⟨a',ha',hg'⟩ := (s b).hunt (e (Fin.last b)) n (eventually_all.mpr ha)
    refine ⟨Fin.snoc a a', fun i => ?_, fun j => ?_⟩
    · convert ha' (i (Fin.last _)) (i ∘ Fin.castSucc) using 1
      funext j
      induction j using Fin.lastCases <;> simp
    · induction j using Fin.lastCases with
      | last => simpa using hg'
      | cast j => simpa using hg j

omit [Fintype J] in
public lemma richSamples (s : ℕ → Spur p) {b : ℕ}
    (slot : J ↪ Fin b) (e : J → ℕ+) (v : J → ℂ_[p]) (hv : v ∈ torus J ℂ_[p])
    {S} (unit : S ⊆ torus J ℂ_[p]) (h : ∀ᶠ a in spurUF s b,
      (fun j => v j * jet s a (slot j) ^ (e j).val) ∈ S) :
    Rich S where
  unit := unit
  grid n hn := by
    obtain ⟨a,ha,hg⟩ := jet_grid s n b (Function.extend slot e 1) _ h
    refine ⟨fun j i => v j * (s (slot j)).seq (a (slot j) i) ^ (e j).val, ?_, ?_, ?_⟩
    · intro j i; simp [hv j, Spur.unit]
    · intro j i i' hij
      rw [← mul_sub, norm_mul, hv j, one_mul]
      simpa only [slot.injective.extend_apply] using hg (slot j) hij
    · intro i
      simpa only [jet, slot.injective.extend_apply] using
        ha (Function.extend slot i (fun _ => ⟨0,hn⟩))

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
