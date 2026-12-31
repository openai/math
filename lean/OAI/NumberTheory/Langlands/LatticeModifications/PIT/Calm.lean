module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Surge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase

/-!
# Calm insertion and patient trim

Operational form of single-insertion rebates. The year's protocol
issues an insertion test for tokens of sufficiently tiny width.
Once the upper width limit is given, the bounds of the test don't
depend on how tiny the width is chosen. Allow a passive trim with
a tiny deficit relative to the token bundle's own marker if the
bundle keeps positive coverage in each slot; here the tolerance for
the deficit may depend on this positive margin, but the upper width
limit does not.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology
open scoped Ac

variable {I : Type} {M : Machine I}
variable (s : Station I) (p : Lamps M)

/-- Trim toll. Deficit measured in passive cost. -/
def Reduced (i : I) (d : ℝ) {Y : (M.N i)} (g : Coin (M.bench i) Y) :=
  ∃ (X E : M.N i) (q : Mor X (Y ⊗ₒ E)), TurnedVia g q ∧ (p i).cost.deficit q ≤ d

structure QuietBox (i : I) (R ε d δ η : ℝ) : Prop where
  mild {B : Tokens} {g} : Box s.F (s.K i) R B → (∀ j, B.widthR j ≤ d) →
    Mint M i B g → Mild s p i R ε g
  trim {B : Tokens} {m g} :
    TestWord s.F (s.K i) R B m → Margin s.F δ B → (∀ j, B.widthR j ≤ d) →
    Reduced p i (η * (s.s i).unit m) g → Mild s p i R ε (Y := B) g

def Calm :=
  ∀ R ε, 0 < R → 0 < ε → ∃ d > 0, ∀ δ > 0, ∃ η > 0,
    ∀ᶠ i in s.U.f, QuietBox s p i R ε d δ η

variable {s p}

theorem Calm.mint (h : Calm s p)
    {B : I → Tokens} {g : Coins M B}
    (a : Allowed s.U s.K s.F B)
    (w : Approaches s.U s.F (fun i => (B i).width) 0)
    (k : ∀ᶠ i in s.U.f, Mint M i _ (g i)) :
    Still s p g := by
  intro R ε r l
  obtain ⟨d,t,f⟩ := h _ _ r l
  obtain ⟨η,_,u⟩ := f 1 zero_lt_one
  obtain ⟨c,j,z⟩ := exists_rat_btwn (lt_min r t)
  have small : ∀ᶠ i in s.U.f, ∀ j ∈ s.F, (B i).width j ≤ c :=
    (eventually_all_finset _).mpr fun j' _ =>
      (tendsto_pi_nhds.mp w.tendsto j').eventually (ge_mem_nhds (by exact_mod_cast j))
  filter_upwards [a.valid,a.fits,w.current,w.le,k,u,small] with i v f w n k u b
  have bd j : (B i).widthR j ≤ min R d := by
    by_cases e : j ∈ s.F
    · exact (Rat.cast_le.mpr (b j e)).trans z.le
    · rw [Tokens.widthR,w j e,Rat.cast_zero]
      exact (lt_min r t).le
  exact u.mild ⟨v,f,w,n,fun j => le_of_le_min_left (bd j)⟩
    (fun j => le_of_le_min_right (bd j)) k

/-- Bid with vanishing normalized deficit. -/
def Patient (s : Station I) (p : Lamps M) (m : I → Marker)
    {B : I → Tokens} (g : Coins M B) :=
  ∀ η > 0, ∀ᶠ i in s.U.f, Reduced p i (η * s.unit m i) (g i)

/-- Word entering positive slots, in a box. -/
def Pool (s : Station I) (m : I → Marker)
    (B : I → Tokens) (R : ℝ) :=
  ∃ δ > 0, ∀ᶠ i in s.U.f, TestWord s.F (s.K i) R (B i) (m i) ∧ Margin s.F δ (B i)

/-- Double sequence consisting of valid bids at shrinking fees passes as mild. -/
theorem Calm.patient (h : Calm s p)
    {B : ℕ → I → Tokens} {g : ∀ n, Coins M (B n)} {m : ℕ → I → Marker}
    (small : ∀ d > 0, ∀ᶠ n in atTop, Pool s (m n) (B n) d)
    (k : ∀ᶠ n in atTop, Patient s p (m n) (g n)) :
    Surge s p g := by
  intro R ε r l
  obtain ⟨d,t,f⟩ := h _ _ r l
  filter_upwards [small _ (lt_min r t),k] with n ⟨δ,dt,e⟩ P
  obtain ⟨η,a,u⟩ := f δ dt
  filter_upwards [e,P η a,u] with i ⟨e,b⟩ p q
  exact q.trim (e.mono (min_le_left ..)) b (fun j => le_of_le_min_right (e.bound j)) p

theorem pool_mark {x : Qty} {B : I → Tokens} {m d}
    (h : Mark s x B m) (u : ∀ᶠ i in s.U.f, ∀ j, (B i).widthR j ≤ d) :
    Pool s m B d := by
  obtain ⟨_,δ,t,e⟩ := h.test
  refine ⟨δ,t,?_⟩
  filter_upwards [e,u] with i ⟨w,b⟩ u
  exact ⟨{ w with bound := u }, b⟩

theorem pool_shrinking {x : ℕ → Qty} {B : ℕ → I → Tokens} {m : ℕ → I → Marker}
    (h : ∀ᶠ n in atTop, Mark s (x n) (B n) (m n) ∧
      Tendsto (fun i => (B n i).width) s.U.f (𝓝 (x n)))
    (t : Tendsto x atTop (𝓝 0)) (d : ℝ) (v : 0 < d) :
    ∀ᶠ n in atTop, Pool s (m n) (B n) d := by
  obtain ⟨c,k,r⟩ := exists_rat_btwn v
  have a : ∀ᶠ n in atTop, ∀ j ∈ s.F, x n j < c :=
    (eventually_all_finset _).mpr fun j _ =>
      (tendsto_pi_nhds.mp t j).eventually (gt_mem_nhds (by exact_mod_cast k))
  filter_upwards [a,h] with n f ⟨h,t⟩
  refine pool_mark h ?_
  have b : ∀ᶠ i in s.U.f, ∀ j ∈ s.F, (B n i).width j ≤ c :=
    (eventually_all_finset _).mpr fun j p =>
      (tendsto_pi_nhds.mp t j).eventually (ge_mem_nhds (f _ p))
  filter_upwards [b,h.width.current] with i b w j
  by_cases e : j ∈ s.F
  · exact (Rat.cast_le.mpr (b j e)).trans r.le
  · rw [Tokens.widthR,w j e,Rat.cast_zero]
    exact v.le

theorem patient_of_trim (floor : unitFloor s p)
    (h : ∀ i, (p i).Good) {B : I → Tokens} {g : Coins M B} {m}
    {X E : Battery M}
    (q : ∀ i, Mor (X i) (M.V i (B i) ⊗ₒ E i))
    (via : ∀ᶠ i in s.U.f, TurnedVia (g i) (q i))
    (sm : Small s p m (fun i => ((p i).eval.map (q i)).range.quot)) :
    Patient s p m g := by
  obtain ⟨c,k,e⟩ := floor
  intro η t
  filter_upwards [via,e,sm.eventually (ge_mem_nhds (mul_pos k t))] with i a e b
  refine ⟨_,_,_,a,?_⟩
  have u := (s.s i).unit_pos (m i)
  apply le_of_mul_le_mul_left _ (h i).unit_pos
  rw [← (h i).ν_deficit, ← mul_assoc]
  exact ((div_le_iff₀ u).mp b).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e t.le) u.le)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
