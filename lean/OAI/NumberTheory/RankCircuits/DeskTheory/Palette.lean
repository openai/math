module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Offer
public import OAI.NumberTheory.RankCircuits.DeskTheory.Shadow

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open NumberField Filter Spectrum
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Scene} {α β : Type}
variable {p : Nat.Primes}

variable {P : Setup K S} {I J : Type}

namespace Fieldwork


open scoped Pointwise in
lemma dilate (F : Frame S) (b : Band) {d : ℝ} (hd : 0 < d) :
    d • F.slab b = F.slab (b.scale d) := by
  have h (q : F.M) : d • q ∈ F.slab (b.scale d) ↔ q ∈ F.slab b := by
    change d*q.fst ∈ b.scale d ↔ _
    exact b.mul_mem_scale hd _
  ext q
  constructor
  · rintro ⟨x,m,rfl⟩
    exact (h x).mpr m
  · intro m
    exact ⟨d⁻¹ • q, (h _).mp (by rwa [smul_inv_smul₀ hd.ne']), smul_inv_smul₀ hd.ne' q⟩

lemma divisor_pos (b : Band) {k : ℝ} (hk : 1 < k) : 0 < factor b k :=
  add_pos b.pos' (div_pos (half_pos (sub_pos.mpr b.lt)) (sub_pos.mpr hk))

/-- Suitable prime for this entry. -/
def Fits (a : Entry K) (B : Band) (j : ℤ) (p : Nat.Primes) :=
  Unram K p ∧ (B.scale ((p.val:ℝ)^j)).Inside a.band

variable {e : I → Entry K} {b : Band} {j : ℤ} {k : ℝ}

lemma Fits.unique {B} (sep : Separate e) {i i'}
    (h : Fits (e i) B j p) (h' : Fits (e i') B j p)
    (eqn : (e i).color = (e i').color) : i = i' := by
  by_contra ne
  obtain ⟨x,hx⟩ := Set.nonempty_Ioo.mpr (B.scale ((p.val:ℝ)^j)).lt
  exact Set.disjoint_left.mp (sep ne eqn) (h.2.subset hx) (h'.2.subset hx)

def coin (b : Band) (k : ℝ) (j : ℤ) (a : Entry K) (p : Nat.Primes) :=
  a.order * Shadow.toll p j / factor b k

lemma reward_coin [PrismAPI] [IsGalois ℚ K] {x : Desk P α} {a : Entry K}
    {v : FinPlace K} (hk : 1 < k)
    (h : Fits a (expand b k hk) j v.1) {σ}
    (col : frobeniusAt v.2 ^ j * σ = a.color)
    {f : α → 𝓞 K} (tag : x.Tagged a f) :
    Reward x b (hue σ ∘ f) v (coin b k j a v.1) := by
  let F : Frame S := Classical.ofNonempty
  have nn : 0 ≤ coin b k j a v.1 := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Shadow.toll_pos _ _).le) (divisor_pos b hk).le
  rcases nn.eq_or_lt with hz|pos
  · exact .inl hz.symm
  · refine .inr ⟨pos,k,hk,F,?_⟩
    rw [coin,mul_div_cancel₀ _ (divisor_pos b hk).ne']
    refine Shadow.norm_tag h.1 _ F (F.slab_cell _) j σ a.order f ?_
    rw [col, dilate F _ (Model.scale_pos _ _)]
    exact tag v _ _ h.2

lemma palette [PrismAPI] [IsGalois ℚ K] [Fintype I] {s : I → Finset Nat.Primes}
    (hk : 1 < k) (sep : Separate e)
    (fits : ∀ i, ∀ p ∈ s i, Fits (e i) (expand b k hk) j p)
    (r : ℝ) (le : r ≤ wt K * ∑ i, ∑ p ∈ s i, coin b k j (e i) p) :
    ∃ σ, Offer P e b σ r := by
  classical
  let ps := Finset.univ.biUnion s
  let vs : Finset (FinPlace K) := ps.sigma (fun _ => Finset.univ)
  let ok (σ : Gal(K/ℚ)) (v : FinPlace K) (i : I) :=
    v.1 ∈ s i ∧ frobeniusAt v.2 ^ j * σ = (e i).color
  let c i p := coin b k j (e i) p
  let m σ v := ∑ i, if ok σ v i then c i v.1 else 0
  have across (v : FinPlace K) (i : I) :
      (∑ σ, if ok σ v i then c i v.1 else 0) =
        if v.1 ∈ s i then c i v.1 else 0 := by
    by_cases hv : v.1 ∈ s i
    · simp [ok,hv, ← eq_inv_mul_iff_mul_eq]
    · simp [ok,hv]
  let D : ℝ := Module.finrank ℚ K
  have up (i : I) :
      (∑ v ∈ vs, if v.1 ∈ s i then c i v.1 else 0) =
        D * ∑ p ∈ s i, c i p := by
    have fil : ps.filter (· ∈ s i) = s i := by
      ext p
      exact Finset.mem_filter.trans (and_iff_right_of_imp fun h =>
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
    rw [Finset.sum_sigma]
    simp only [FinEmb, Finset.sum_const,Finset.card_univ,Embeddings.card,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_filter, fil, D]
  have total : ∑ _σ : Gal(K/ℚ), r ≤ ∑ σ, wt K * ∑ v ∈ vs, m σ v := by
    have point (v) : ∑ σ, m σ v = ∑ i, if v.1 ∈ s i then c i v.1 else 0 := by
      unfold m
      rw [Finset.sum_comm]
      simp_rw [across]
    rw [← Finset.mul_sum,Finset.sum_comm]
    simp_rw [point]
    rw [Finset.sum_comm]
    simp_rw [up]
    rw [← Finset.mul_sum,mul_left_comm,Finset.sum_const,Finset.card_univ,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)
  obtain ⟨σ,-,hs⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty total
  refine ⟨σ, ?_⟩
  intro α x f tag
  refine ⟨vs,m σ,?_,hs⟩
  intro v _
  by_cases h : ∃ i, ok σ v i
  · obtain ⟨i,hi⟩ := h
    have eqn (l) : ok σ v l ↔ l = i :=
      ⟨fun hl => Fits.unique sep (fits l _ hl.1) (fits i _ hi.1) (hl.2.symm.trans hi.2),
        by rintro rfl; exact hi⟩
    simpa [m,eqn,c] using reward_coin hk (fits _ _ hi.1) hi.2 (tag i)
  · exact .inl (by simp [m,not_exists.mp h])

end Fieldwork

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
