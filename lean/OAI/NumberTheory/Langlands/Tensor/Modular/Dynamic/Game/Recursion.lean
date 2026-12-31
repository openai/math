module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Toggle
public import OAI.NumberTheory.Langlands.Tensor.Modular.Dynamic.Charge

/-!
# Dynamic powering, finite lemma

We recurse on products of toggle versions. A priori toggles are neither
low-cost errors nor cheap restrictions of the supply. In the recursion,
try to make an error by synchronizing toggles, so they're all in the
low-cost version for a given side (finite or archimedean). Pay for this
change via cashing in the differences: exact Boolean rank of high powers
of differences. The cash-in uses unrestricted scalars. So the recursive
claim covers any overall scalar multiple of remaining slots. **Split the
scalar before deciding which side to synchronize for!**
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular.Dynamic

variable {X α β K : Type} [Field K]

/-- Parameters of the recursion. One slot: demand format A,
supply y on D, approximant u on A.

* Cost C large enough for supply, slot cardinalities, etc.
* Rate scale w for accounting.
* T slot count where recursion can bottom out paying trivial rank.
* Differences of toggles have bit cost B; if a branch has a tiny
  fraction ≤q of differences, that's negligible cost.
* Toggle synchronization gets a slot cost saving L.
-/
structure Game (A : Format X α) (u : α → K) (D : Format X β) (y : β → K)
    (C w T B q L : ℝ) : Prop where
  rates : 1 ≤ w
  room : w ≤ C
  cutoff : 1 ≤ T
  bits_nonneg : 0 ≤ B
  fraction : (2 : ℝ)^(-w) = q
  saving : 0 ≤ L
  tiny : (L+B)*q ≤ 1
  supply_nonzero : y ≠ 0
  supply_bits (i) : Bits (y i) C
  size : Fits α C
  supply_size : Fits β C
  split (x : K) : ∃ z : Bool → K, x = ∑ a, z a ∧ ∀ a, Side a (z a) C
  cash (s : ℕ) (hs : q*T ≤ s) :
    Rank (A.pow s) (tpow u s) (D.pow s) (tpow y s) (w*s)

namespace Game

variable {A : Format X α} {u : α → K} {D : Format X β} {y : β → K} {C w T B q L : ℝ}

private def Goal (_ : Game A u D y C w T B q L) (m : ℕ) : Prop :=
  ∀ (p : Fin m → Bool → α → K), (∀ i, Toggle u L B (p i)) →
    ∀ (a : Bool) (z : K),
      SoftRank (A.pow m) (z • tpi (fun i => p i a))
        (D.pow m) (tpow y m) (budget (-L*T) C m) (budget (C*T) w m)

variable (G : Game A u D y C w T B q L)

include G

theorem frac_pos : 0 < q := by rw [← G.fraction]; positivity

theorem frac_le : q ≤ 1 := by
  rw [← G.fraction]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [G.rates])

variable [CharZero K] [Finite X] [Finite β] {m : ℕ}

/-- One branch after synchronizing at b, with s differences. -/
private theorem branch
    (ih : ∀ l < m, G.Goal l)
    (hm : T ≤ m)
    {l s : ℕ} (len : m = l+s) (b : Bool) (z : K) (hz : Side b z C)
    (p : Fin l → Bool → α → K) (hp : ∀ i, Toggle u L B (p i))
    (v : Fin s → α → K)
    (prop : ∀ i, ∃ c : K, v i = c • u)
    (bits : ∀ i j, Bits (v i j) B) :
    SoftRank ((A.pow l).prod (A.pow s)) (z • outer (tpi (fun i => p i b)) (tpi v))
      ((D.pow l).prod (D.pow s)) (outer (tpow y l) (tpow y s))
      ((budget (-L*T) C m - 1) + -(2*q*m+w*s))
      ((budget (C*T) w m - 1) + -(2*q*m+w*s)) := by
  rcases le_total (s : ℝ) (q*m) with few|many
  · -- Too few differences (possibly none). Discard the branch.
    apply SoftRank.error
    intro j
    have e₁ : Side b ((tpi fun i => p i b) j.1) (-L*l) :=
      Side.prod_const fun i => (hp i).side ..
    have e₂ : Side b (tpi v j.2) (B*s) :=
      Side.prod_const fun i => (bits i _).side b
    exact ((hz.mul (e₁.mul e₂)).mono
      (discard_bound G.rates G.room len few hm (G.cutoff.trans hm)
        G.frac_le G.saving G.bits_nonneg G.tiny)).error
  · -- Cash in the s differences and recurse on l.
    have qs : q*T ≤ s := (mul_le_mul_of_nonneg_left hm G.frac_pos.le).trans many
    have spos : 0 < s := by
      exact_mod_cast lt_of_lt_of_le (mul_pos G.frac_pos (zero_lt_one.trans_le G.cutoff)) qs
    have s1 : (1 : ℝ) ≤ s := by exact_mod_cast spos
    have rank : Rank (A.pow s) (tpi v) (D.pow s) (tpow y s) (w*s) := by
      choose c hc using prop
      rw [funext hc, tpi_smul]
      exact (G.cash s qs).smul _
    apply (SoftRank.cash (ih l (by omega) p hp b) rank
      (G.supply_size.pow s) (bits_tpow G.supply_bits s) z).mono
    · exact cash_bound _ G.rates G.room len many s1
    · apply le_trans _ (cash_bound _ G.rates le_rfl len many s1)
      have : 0 ≤ w := zero_le_one.trans G.rates
      exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))

/-- Synchronize to b in a product currently on a. -/
private theorem synchronize
    (ih : ∀ l < m, G.Goal l)
    (hm : T ≤ m)
    (p : Fin m → Bool → α → K) (hp : ∀ i, Toggle u L B (p i))
    (a b : Bool) (z : K) (hz : Side b z C) :
    SoftRank (A.pow m) (z • tpi (fun i => p i a))
      (D.pow m) (tpow y m) (budget (-L*T) C m - 1) (budget (C*T) w m - 1) := by
  let v i (c : Bool) := if c then p i a - p i b else p i b
  have eq : (fun i => p i a) = (fun i => ∑ c, v i c) := by
    funext i
    simp [v]
  rw [eq, tpi_sum, Finset.smul_sum]
  refine SoftRank.sum ?_ (total G.fraction ..) (total G.fraction ..)
  intro mask
  obtain ⟨l, s, e, len, left, right, fee⟩ := partitions mask q w
  let p₁ i := p (e (.inl i))
  let p₂ j := p (e (.inr j))
  have split :
      Reindex (A.pow m) (tpi (fun i => v i (mask i)))
        ((A.pow l).prod (A.pow s))
        (outer (tpi (fun i => p₁ i b)) (tpi (fun j => p₂ j a - p₂ j b))) := by
    simpa [v, left, right, p₁, p₂] using Reindex.split e A (fun i => v i (mask i))
  rw [fee]
  apply SoftRank.reindex _ (split.smul z) (Reindex.split_pow e D y)
  exact G.branch ih hm len b z hz p₁ (fun i => hp _) _
    (fun j => (hp _).prop ..) (fun j k => (hp _).bits ..)

variable [Finite α]

private theorem run (m : ℕ) : G.Goal m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p hp a x
    rcases le_total (m : ℝ) T with small|hm
    · -- Pay the full rank.
      have le : C*m ≤ budget (C*T) w m := by
        have hw := zero_le_one.trans G.rates
        exact (mul_le_mul_of_nonneg_left small (hw.trans G.room)).trans
          (le_add_of_nonneg_right (by positivity))
      exact ((Rank.any (tpow_ne_zero G.supply_nonzero m) (G.size.pow m)).mono le).soft
    · obtain ⟨z, rfl, hz⟩ := G.split x
      rw [Finset.sum_smul]
      exact (SoftRank.sum_const (fun b => G.synchronize ih hm p hp a b (z b) (hz b))
        Fits.bool).mono (by linarith) (by linarith)

/-- From the toggle decomposition of a slot demand to a modular
approximation at power m. -/
theorem finish {t : α → K}
    (decomp : ∃ (p : Bool → Bool → α → K) (z : Bool → K),
      (∀ j, Toggle u L B (p j)) ∧ t = ∑ j, z j • p j false)
    (m : ℕ) :
    SoftRank (A.pow m) (tpow t m)
      (D.pow m) (tpow y m)
      (m + budget (-L*T) C m) (m + budget (C*T) w m) := by
  obtain ⟨p, z, hp, rfl⟩ := decomp
  rw [tpow, tpi_sum]
  apply SoftRank.sum_const
  · intro a
    rw [tpi_smul]
    exact G.run m (p ∘ a) (fun _ => hp _) false _
  · simpa using Fits.bool.pow m

end Game
end OAI.NumberTheory.Langlands.Tensor.Modular.Dynamic
