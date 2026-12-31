module

public import OAI.NumberTheory.Langlands.InverseDetect
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Tame
public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI
public import OAI.NumberTheory.Langlands.BZ.Classification
import OAI.NumberTheory.Langlands.BZ.ClassificationMore
import OAI.NumberTheory.Langlands.MerUnits.LocalFinite
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Detection at finite places
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open _root_.NumberField FiniteRS BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {F : Type} [Field F] [NumberField F] {n : ℕ}
  {σ : HilbDual (MGL n (Adele F))}

private lemma norm_pair_root [Theory] [Classification K]
    (π τ : Irr K) (hn : 0 < π.rank) (hc : Cuspidal π.rep)
    (hp : π.Tempered) (ht : τ.Tempered) (hr : τ.rank ≤ π.rank)
    (a : ℂ) (h : a ∈ pairRoots π τ) : ‖a‖ = 1 := by
  obtain ⟨s, hs, h⟩ := Multiset.mem_bind.mp h
  obtain ⟨t, ht', h⟩ := Multiset.mem_bind.mp h
  obtain ⟨j, hj, h⟩ := Multiset.mem_bind.mp h
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp h
  change z ∈ uscRoots s.base t.base at hz
  have es : π.blocks = {s} ∧ s.ht = 0 := by
    obtain ⟨l, e⟩ := (Irr.cuspidal_iff_blocks hn).mp hc
    rw [e, Multiset.mem_singleton] at hs
    rw [hs]
    exact ⟨e, rfl⟩
  have er : s.base.rank = π.rank := by
    rw [← π.sum_blocks_rank, es.1, Multiset.map_singleton, Multiset.sum_singleton,
      Seg.rank, es.2, zero_add, one_mul]
  have et : t.ht = 0 := by
    obtain ⟨_, _, e⟩ := (Roots.mem _ _ _).mp hz
    have et : t.base.rank = π.rank := (congrArg Irr.rank e).symm.trans er
    have hrt : t.rank ≤ τ.rank := by
      rw [← τ.sum_blocks_rank]
      exact Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
        (Multiset.mem_map_of_mem _ ht')
    rw [Seg.rank, et] at hrt
    nlinarith
  have hj' : j = 0 := by simpa [es.2] using hj
  simp [es.2, et, hj', hp s hs, ht t ht', Roots.norm_eq hz]

theorem Test.circle [Theory] [AllClassification] [NeZero n]
    {S : Finset (FinPlace F)} {π : AutoFamily F n} (h : Test S π)
    {m : ℕ} (hm : m ≤ n) {τ : AutoFamily F m} (ht : τ.Tempered) :
    OnCircle S (π.pair τ) :=
  fun v hv ↦ norm_pair_root _ _ (show 0 < n from NeZero.pos _) (h.inside v hv)
    ((π v).tempered_nonarch.mp (h.tempered v)) ((τ v).tempered_nonarch.mp (ht v)) hm

section Multiplicativity

variable {ι : Type} [Fintype ι]

private lemma gamma_sum [Theory] {ψ : AddCharacter K} (h : ψ ≠ 1) (p q : Irr K)
    (t : ι → Irr K) (hs : q.support = ∑ i, (t i).support) :
    pairGamma ψ q p = ∏ i, pairGamma ψ (t i) p := by
  rw [Factors.support h, hs]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Multiset.map_add, Multiset.prod_add, ih, Finset.prod_cons,
      ← Factors.support h]

theorem gamma_finite [Theory] (π : AutoFamily F n) (D : CuspSupport σ) (v : FinPlace F)
    (h : stdCharacter v.Comp ≠ 1) :
    RS.pairGamma (π v) (σ.loc v) =
      ∏ i, (RS.pairGamma (π v) ((D.D.τ i).loc v)).translate (D.D.b i) := by
  rw [RS.pairGamma_nonarch, Factors.symm h, gamma_sum h _ _ _ (D.finite v)]
  exact Finset.prod_congr rfl fun _ _ ↦ by
    rw [Factors.nu h, Factors.symm h, RS.pairGamma_nonarch]

private lemma bind_map {α β} (t : ι → α) (f : α → Multiset β) :
    ((Finset.univ : Finset ι).val.map t).bind f = ∑ i, f (t i) := by
  change (((Finset.univ : Finset ι).val.map t).map f).sum = _
  rw [Multiset.map_map]
  rfl

private lemma roots_sum [PairTheory] (p q : Irr K) (t : ι → Irr K)
    (hs : q.blocks = ∑ i, (t i).blocks) :
    pairRoots q p = ∑ i, pairRoots (t i) p := by
  rw [← bind_map t Irr.blocks] at hs
  rw [PairRoots.blocks hs, bind_map]

theorem factor_finite [PairTheory] (π : AutoFamily F n) (D : CuspSupport σ)
    (ht : Tame D) (v : FinPlace F) :
    MerUnits.ofRoots (resCard v.Comp) (pairRoots (π v).toIrr (σ.loc v).toIrr) =
      ∏ i, ((π.pair (D.D.τ i).loc).localFactor v).translate (D.D.b i) := by
  rw [PairRoots.symm, roots_sum _ _ _ (ht.blocks v), MerUnits.ofRoots_sum]
  exact Finset.prod_congr rfl fun _ _ ↦ by
    rw [PairRoots.nu, PairRoots.symm, ← MerUnits.translate_ofRoots (one_lt_resCard _),
      v.resCard_comp]
    rfl

end Multiplicativity

section LocalLaw

open _root_.MeasureTheory RS

variable [MeasurableSpace K] [BorelSpace K] [NeZero n]
  {p q : Irr K} {μ : Measure (MGL n K)} {ψ : AddCharacter K}
  {W W' : MGL n K → ℂ} {Φ Φ' : (Fin n → K) → ℂ}

private lemma uniform {α : Type*} {m : Multiset α} {f : α → ℝ} (h : ∀ x ∈ m, |f x| < 1 / 2) :
    ∃ C, C < 1 / 2 ∧ ∀ x ∈ m, -C ≤ f x := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, by norm_num, by simp⟩
  | @cons a m ih =>
    obtain ⟨C, hc, hm⟩ := ih (fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))
    refine ⟨max C |f a|, max_lt hc (h _ (by simp)), fun x hx ↦ ?_⟩
    rcases Multiset.mem_cons.mp hx with rfl|hx
    · exact (neg_le_neg (le_max_right ..)).trans (neg_abs_le _)
    · exact (neg_le_neg (le_max_left ..)).trans (hm x hx)

omit [NeZero n] in
private lemma covers_finite {hp : p.rank = n} {hq : q.rank = n}
    (ht : p.Tempered) (hb : ∀ s ∈ q.blocks, |s.exp| < 1 / 2)
    (bal : BalancedFE .equal ψ p q hp hq μ)
    (hw : W ∈ Whittaker ψ (p.repAt hp))
    (hw' : W' ∈ Whittaker ψ⁻¹ (q.repAt hq)) (hf : IsLocalSB Φ)
    {I} (h : IsIntegral .equal μ W W' Φ I) : Covers μ W W' Φ (Set.Ici (1 / 2)) I := by
  obtain ⟨C, hc, hu⟩ := uniform hb
  exact fun z hz ↦ bal.value hw hw' hf h (B := 0) (fun s hs ↦ by rw [ht s hs, neg_zero])
    hu (by rw [zero_add]; exact hc.trans_le hz)

theorem finite_pairLaw [Theory] [Classification K] {strong : Prop}
    (hp : p.rank = n) (hq : q.rank = n) (hψ : ψ ≠ 1) (hm : IsMeasure μ)
    (ht : p.Tempered) (hb : ∀ s ∈ q.blocks, |s.exp| < 1 / 2)
    (hw : W ∈ Whittaker ψ (p.repAt hp))
    (hw' : W' ∈ Whittaker ψ⁻¹ (q.repAt hq))
    (hd : tilde W ∈ Whittaker ψ⁻¹ (p.dual.repAt hp))
    (hd' : tilde W' ∈ Whittaker ψ (q.dual.repAt hq))
    (hf : IsLocalSB Φ) (hf' : IsLocalSB Φ') (ef : Φ' = ψ.fourierVec Φ)
    (hs : strong → Cuspidal p.rep ∧ Φ 0 = 0) :
    ∃ I I', PairLaw μ W W' Φ Φ' strong (signedGamma ψ p q) I I' := by
  have ht' := p.tempered_dual_iff.mpr ht
  have hb' : ∀ s ∈ q.dual.blocks, |s.exp| < 1 / 2 := by
    rw [Irr.blocks_dual]
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hs
    rw [Seg.exp_dual, abs_neg]
    exact hb _ ht
  have b := Theory.balanced .equal hψ ht.generic
    (q.generic_iff_unlinked.mpr (.of_abs_lt hb)) (NeZero.pos n) hp hq hm
  have b' := Theory.balanced .equal (inv_ne_one.mpr hψ) ht'.generic
    (q.dual.generic_iff_unlinked.mpr (.of_abs_lt hb')) (NeZero.pos n) hp hq hm
  subst Φ'
  apply exists_pairLaw (b.fe hw hw' hf)
    (covers_finite ht hb b hw hw' hf)
    (covers_finite ht' hb' b' hd (by rwa [inv_inv]) hf')
  intro I h s z _
  exact b.value_cusp_zero (hs s).1 hw hw' hf (hs s).2 h z

end LocalLaw

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
