module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Monitor
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Compose
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Rank
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Solo

/-!
# From voices to polynomial ranks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio

open ArithmeticGeometry.Langlands

set_option autoImplicit false


open Module Polynomial Away

variable {G E K L M ι : Type} [Group G] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] [Fintype ι]
  [Field L] [AddCommGroup M] [Module L M] [FiniteDimensional L M]
variable {S : Script G E}

/-- A successful voice run measures polynomial ranks. -/
structure Record (V : Voice S K ι) (n : ℕ) (j : E →+* L) (A : End L M) : Prop where
  good : V.Good
  rank (p) : V.rank p = n * band j A p

theorem record [TopologicalSpace G] [Algebra K L] (X : FRep L G) {A : End L M}
    (pres : Presents X S.I S.w A) (pos : 0 < finrank L M) (c : Codec E K)
    (R : Rows G K) (n : ℕ) (hn : 0 < n)
    (iso : ((FRep.of R.act).baseChange L).Iso (X.copies n))
    (card : Fintype.card R.ι = Fintype.card ι)
    (tick : ∀ {g t}, S.tick g t → c.emb t = R.coeff g)
    (near : ∀ {d g h}, S.near d g h → ‖R.row g - R.row h‖ ≤ grain K d)
    (stab : ∀ i ∈ S.I, S.w*i*S.w⁻¹ ∈ S.I) :
    ∃ V : Voice S K ι, V.c = c ∧ Record V n ((algebraMap K L).comp c.emb) A := by
  obtain ⟨V,rfl,hp,hg⟩ := Compose.sing c stab tick near card
  obtain ⟨e,he⟩ := hp.compare pres iso
  have m := through n V.wind.act A e he V.c.emb
  refine ⟨V,rfl,hg ?_,m⟩
  have h := m 1
  rw [band_one,band_one] at h
  exact finrank_pos_iff.mp (h.symm ▸ Nat.mul_pos hn pos)

variable {L' M' : Type} [Field L'] [AddCommGroup M'] [Module L' M'] [FiniteDimensional L' M']

def Edge (r : ℝ) (p : E[X]) : Prop :=
  ∀ x, p.IsRoot x → IsIntegral ℤ x ∧ (∀ σ : E →+* ℂ, ‖σ x‖ ≤ r) ∧
    ((∀ σ : E →+* ℂ, ‖σ x‖ = r) → p.rootMultiplicity x ≤ 1)

structure Release (j : E →+* L) (j' : E →+* L') (A : End L M) (B : End L' M')
    (r : ℝ) (full : Prop) : Prop where
  null (x : E) (k : ℕ) : Jordan.nullity A (j x) k = Jordan.nullity B (j' x) k
  ann : ∃ p : E[X], p ≠ 0 ∧ minpoly L A ∣ p.map j ∧ minpoly L' B ∣ p.map j' ∧
    (full → Edge r p)

variable {perm : Permit}

structure Downloads (perm : Permit) : Prop where
  mix : MixExtraction perm
  rank : MixRank perm
  two : TwoExtraction perm

theorem release (down : Downloads perm) {K' : Type}
    [NontriviallyNormedField K'] [LocalFld K'] [IsUltrametricDist K'] [Nonempty ι]
    {V : Voice S K ι} {U : Voice S K' ι}
    {j : E →+* L} {j' : E →+* L'} {A : End L M} {B : End L' M'}
    {n : ℕ} (hn : 0 < n)
    (hv : Record V n j A) (hu : Record U n j' B)
    (ne : ∃ x, ‖V.c.emb x‖ ≠ ‖U.c.emb x‖)
    {full : Prop} (live : S.Live perm) (two : full → S.LiveTwo perm) :
    Release j j' A B S.speed full := by
  have eq (p) : band j A p = band j' B p :=
    Nat.eq_of_mul_eq_mul_left hn (by
      rw [← hv.rank, ← hu.rank]
      exact Duet.rank hv.good hu.good live down.mix down.rank ne p)
  constructor
  · intro x k
    rw [nullity,nullity,eq,eq]
  obtain ⟨p,hp,-⟩ := Duet.minpoly hv.good hu.good live down.mix ne
  have pn : p ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hp
    exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral _) hp.symm
  have ann : band V.c.emb V.wind.act p = 0 := by
    rw [band_zero_iff,hp,minpoly.aeval]
  change V.rank p = 0 at ann
  rw [hv.rank,mul_eq_zero] at ann
  have z := ann.resolve_left hn.ne'
  refine ⟨p,pn,minpoly.dvd _ _ ((band_zero_iff ..).mp z),?_,?_⟩
  · rw [eq] at z
    exact minpoly.dvd _ _ ((band_zero_iff ..).mp z)
  · intro h x hx
    exact Solo.root hv.good (two h) down.two hp hx

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio
