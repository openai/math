module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Stock
public import OAI.NumberTheory.Langlands.UFrame.Branch
import Mathlib.Data.Set.Countable

/-!
# Buffered stocks along branched frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J} {A : J → Tokens} {p : Addr → ℕ}

-- Variant diagonalization, as for countable reservations.
private lemma minor {ι : Type} [Countable ι] (f : ι → ℕ → ℕ)
    (h : ∀ i, Tendsto (f i) atTop atTop) :
    ∃ g, Tendsto g atTop atTop ∧ ∀ i, g ≤ᶠ[atTop] f i := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨id,tendsto_id,isEmptyElim⟩
  obtain ⟨e,s⟩ := exists_surjective_nat ι
  let ok (n i) : Prop := ∀ k ∈ Finset.range i, i ≤ f (e k) n
  let g n := Nat.findGreatest (ok n) n
  have t : Tendsto g atTop atTop := tendsto_atTop.2 fun i => by
    have h' : ∀ᶠ n in atTop, ok n i := (eventually_all_finset _).mpr fun k _ =>
      (h _).eventually (eventually_ge_atTop i)
    filter_upwards [h',eventually_ge_atTop i] with n hn ni
    exact Nat.le_findGreatest ni hn
  refine ⟨g,t,fun i => ?_⟩
  obtain ⟨k,rfl⟩ := s i
  filter_upwards [t.eventually (eventually_gt_atTop k)] with n hn
  exact (Nat.findGreatest_spec (P:=ok n) (Nat.zero_le n) (by simp [ok])) k
    (Finset.mem_range.mpr hn)

lemma Buffered.over (h : Buffered V p A) (b : U.Branch V) :
    ∀ᶠ i in U.f, Buffered (b.over i) p A := by
  obtain ⟨f,t,h⟩ := h
  exact (b.eventually_iff.mp h).mono fun _ h => ⟨f,t,h⟩

variable [Countable I] {K : J → Kit}

theorem Buffered.branch (b : U.Branch V)
    (g : ∀ᶠ i in U.f, ∀ n : ℕ, ∀ᶠ j in (b.over i).f, ∀ t ∈ A j, n ≤ t.addr.n)
    (h : ∀ᶠ i in U.f, Buffered (b.over i) p A) : Buffered V p A := by
  choose f t q using (fun i : {i // Buffered (b.over i) p A} => i.2)
  obtain ⟨k,tk,hk⟩ := minor f t
  refine ⟨k,tk,b.eventually_iff.mpr ?_⟩
  filter_upwards [g,h] with i g h
  obtain ⟨n,hk⟩ := eventually_atTop.mp (hk ⟨i,h⟩)
  filter_upwards [g n,q ⟨i,h⟩] with j g q t a
  exact (Nat.add_le_add_left (hk _ (g t a)) _).trans (q t a)

lemma Buffered.branch_iff (b : U.Branch V)
    (g : ∀ᶠ i in U.f, Inflating (b.over i) K) (h : ∀ᶠ j in V.f, A j ⊆ (K j).tokens) :
    Buffered V p A ↔ ∀ᶠ i in U.f, Buffered (b.over i) p A := by
  refine ⟨fun a => a.over b, branch b ?_⟩
  filter_upwards [g,b.eventually_iff.mp h] with i g h n
  filter_upwards [h,g n] with j h g t a
  exact g _ (h a)

lemma Usage.branch (b : U.Branch V) (g : ∀ᶠ i in U.f, Inflating (b.over i) K)
    {F : Face} {r : J → Set ℕ} (h : ∀ᶠ i in U.f, Usage (b.over i) K F r A) :
    Usage V K F r A := by
  have v := b.eventually_iff.mpr (h.mono fun _ a => a.valid)
  exact ⟨⟨v, b.eventually_iff.mpr (h.mono fun _ a => a.fits)⟩,
    b.eventually_iff.mpr (h.mono fun _ a => a.regular),
    b.eventually_iff.mpr (h.mono fun _ a => a.roles),
    ⟨(Buffered.branch_iff b g v).mpr (h.mono fun _ a => a.spare.batchSpare),
     (Buffered.branch_iff b g v).mpr (h.mono fun _ a => a.spare.roleSpare)⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
