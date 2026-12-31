module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm.Saddle.Cabin
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Tender
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.GradeValid

/-!
# Invoicing

Choose the bank size and saddle once, so that even against adversarial
cuts on the slow words we can realize the claimed credit with a
uniformly finite set of columns through them. Core estimates in
actual lamp lengths (the lamp scale converges to a positive constant).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm

open Supply PIT Filter Tender
open scoped Ac

variable {I : Type} {M : Machine I} {b : Farm M} {n : ℕ}

@[expose] public def rate (b : Farm M) (i) := (b.st.s i).unit (b.mark i)
public lemma rate_pos (b : Farm M) (i) : 0 < b.rate i := (b.st.s i).unit_pos _

namespace Saddle

@[expose] public section
variable (s : Saddle b n)

def ray (i) (j) := (M.book i).mul (s.W i j) (s.Y i j) (s.Z i)

abbrev slowVal (i) (j) := (b.p i).eye.eval (M.V i (s.W i j))

def Offer (high low : ℝ) (m : ℕ) (i : I) : Prop :=
  ∀ L : ∀ j, Sb (s.slowVal i j),
    (∀ j, high * s.unit i j ≤ (len _).sb (L j)) →
    ∃ a : ∀ t : Fin n × Fin m,
        Mor ((b.p i).eye.eval (tUnit _)) (s.slowVal i t.1),
      (∀ t, (a t).range ≤ L t.1) ∧
      low * b.rate i ≤ (len _).sb
        (Finset.univ.sup fun t : Fin n × Fin m => (beam (b.p i).eye (s.ray i t.1) (a t)).range)

end

variable {s : Saddle b n} {i : I}

/-- W and Y concatenate to Z. -/
public lemma Placed.ray (p : s.Placed i) (j : Fin n) :
    CatWords (s.W i j) (s.Y i j) (s.Z i) where
  disj := Finset.disjoint_union_left.mpr
    ⟨p.gap.mono_right Finset.sdiff_subset,disjoint_sdiff_self_right⟩
  eq := by
    rw [W,Y,Finset.union_assoc,Finset.union_sdiff_of_subset (p.wordC j),Z]

namespace Cabin

variable {R δ : ℝ} (c : s.Cabin i R δ)

def light j := c.panel \ (s.bank i).word j

def gust j := (M.book i).mul (s.W i j) (c.light j) c.net

def endL := (M.book i).mul c.net c.extra (s.Z i)

def sourceL j := (M.book i).mul (c.light j) c.extra (s.Y i j)

lemma square (j : Fin n) :
    c.gust j ▷ₐ M.V i c.extra ≫ₐ c.endL =
      (tAssoc ..).hom ≫ₐ _ ◁ₐ c.sourceL j ≫ₐ s.ray i j := by
  have sub := ((s.bank i).subset j).trans c.fit.2.1
  have panel := c.natural.subset
  have above : CatWords (s.W i j) (c.light j) c.net :=
    ⟨Finset.disjoint_union_left.mpr
        ⟨c.gap.mono_right (Finset.sdiff_subset.trans panel),disjoint_sdiff_self_right⟩,
      by erw [W,light,Finset.union_assoc,Finset.union_sdiff_of_subset sub,net]⟩
  have left : CatWords (c.light j) c.extra (s.Y i j) := by
    have d : Disjoint c.panel c.extra := disjoint_sdiff_self_right
    refine ⟨d.mono_left Finset.sdiff_subset, ?_⟩
    have eq : c.panel ∪ c.extra = s.C i := Finset.union_sdiff_of_subset panel
    erw [Y, ← eq, Finset.union_sdiff_distrib,
      Finset.sdiff_eq_self_of_disjoint (d.mono_left sub).symm,light]
  exact (grade_valid (M.R i) _).assoc above ⟨c.pair.2,c.pair.1⟩ left (c.ray j) (by rfl)


private lemma budget {bank : Bank} {m : Marker} {sc : Scale}
    {high S σ ε : ℝ} (P : Fin bank.n → ℝ)
    (n : 0 < bank.n) (hot : 0 ≤ high) (he : 0 < ε) (cap : σ ≤ S)
    (size : ∀ j, high * sc.unit (bank.mark j) ≤ P j)
    (ratio : bank.ratio sc m ≤ ε) :
    (high - (high + S) * ε) * sc.unit m ≤
      (∑ j, bank.copies sc m j * P j) - σ * (ε * sc.unit m) := by
  have h (j : bank.Copies sc m) :
      high * sc.unit (bank.mark j.1) - P j.1 ≤ 0 * sc.unit (bank.mark j.1) := by
    rw [zero_mul]; exact sub_nonpos.mpr (size _)
  have a := Bank.sum_ge n le_rfl hot (le_refl 0) h
  rw [Bank.sum_copies, zero_add] at a
  have u := (sc.unit_pos m).le
  have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ratio hot) u
  have v := mul_le_mul_of_nonneg_right cap (mul_nonneg he.le u)
  linarith only [a,b,v]

include c in
lemma offer (fair : b.Fair)
    {ε η d high low S : ℝ} (hot : 0 ≤ high) (hS : 0 ≤ S)
    (he : 0 < ε) (hd : 0 < d)
    (spare : low ≤ high - (high + S) * ε - ε - S * ε)
    {r vol} (check : Checks (b.st.K i) b.F (b.st.s i) (M.book i) (b.p i).cost vol R ε δ η r)
    (big : r < n)
    (cap : (b.p i).eye.scale ≤ S)
    (ready : 2*d ≤ (b.p i).eye.scale * η)
    (small : n * (2*d) ≤ ε) {m : ℕ} (ample : high ≤ m * d) :
    s.Offer high low m i := by
  intro L hL
  let u := b.rate i
  have up : 0 < u := b.rate_pos i
  let copies : Fin n → ℕ := (s.bank i).copies (b.st.s i) (b.mark i)
  have row : Insert.Row (b.p i).cost c.gust copies (some (η * u)) (ε * u) :=
    check.bank c.a c.panelTest c.natural.plain (c.gap.mono_right c.natural.subset)
      fair.active _ c.fit c.before big.le _ (.inr ⟨rfl,c.margin⟩)
  have ratio := check.ratio c.panelTest fair.active _ c.fit
  let due := high - (high+S)*ε
  have bank :
      due * u ≤ (∑ j, copies j * (len _).sb (L j)) - (b.p i).eye.scale * (ε * u) :=
    budget (bank := s.bank i) (sc := b.st.s i) (m := b.mark i) (fun j => (len _).sb (L j)) (Nat.zero_le r |>.trans_lt big)
      hot he cap hL ratio
  have ready' : 2 * (d*u) ≤ (b.p i).eye.scale * (η * u) := by
    rw [← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ready up.le
  have small' : Fintype.card (Fin n) * (2 * (d*u)) ≤ ε*u := by
    rw [Fintype.card_fin, ← mul_assoc 2 d, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right small up.le
  have ample' : due*u - ε*u ≤ m * (d*u) := by
    rw [← sub_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ up.le
    unfold due
    exact le_trans ((sub_le_self _ he.le).trans (sub_le_self _ (by positivity))) ample
  obtain ⟨a,sub,bound⟩ := invertRow (fair.aboard.full i) (fair.clear i) L c.gust row bank
    (mul_pos hd up) ready' small' ample'
  have single : Insert.Single (b.p i).cost c.endL none (ε*u) := by
    unfold endL
    rw [← c.pair.1]
    exact check.insert c.netTest c.radiate.1 c.pair.2 c.radiate.2
  refine ⟨a,sub,?_⟩
  apply le_trans _ (Tender.radiate (fair.aboard.full i) (fair.clear i)
    (f := fun t : Fin n × Fin m => c.gust t.1) (g := fun t => s.ray i t.1)
    (fun t => c.sourceL t.1) (fun t => c.square t.1) single a)
  apply le_trans _ (sub_le_sub bound le_rfl)
  change low * u ≤ _
  change low ≤ due - ε - S*ε at spare
  linarith only [mul_le_mul_of_nonneg_right spare up.le,
    mul_le_mul_of_nonneg_right cap (mul_nonneg he.le up.le)]

end Cabin

public theorem offers (fair : b.Fair) {high low : ℝ} (hot : 0 ≤ high) (cut : low < high) :
    ∃ n, ∃ s : Saddle b n, s.Ripe ∧ ∃ m, ∀ᶠ i in b.U.f, s.Offer high low m i := by
  obtain ⟨σ,hσ,scale⟩ := fair.scale
  let S := σ+1
  have hs : 0 < S := by unfold S; positivity
  let ε := (high-low) / (high + S + 1 + S)
  have ep : 0 < ε := div_pos (sub_pos.mpr cut) (by positivity)
  have spare : low ≤ high - (high + S)*ε - ε - S*ε := by
    have : (high + S + 1 + S)*ε = high - low := mul_div_cancel₀ _ (by positivity)
    linarith only [this]
  obtain ⟨R,δ,hδ,cabin⟩ := spacious fair
  obtain ⟨vol,pos⟩ := fair.aboard.positive
  obtain ⟨η,hη,r,check⟩ := pos.checks R ε δ ep hδ
  let n := r+1
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  obtain ⟨s,h⟩ := exists_ripe fair n
  let d := min (ε/n) (σ/2*η) / 2
  have hd : 0 < d := by unfold d; positivity
  have hd' : 2*d = min (ε/n) (σ/2*η) := mul_div_cancel₀ _ (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (high / d)
  refine ⟨n,s,h,m,?_⟩
  have hi : σ < S := lt_add_one _
  filter_upwards [cabin s h,check,
    scale.eventually (le_mem_nhds (half_lt_self hσ)),
    scale.eventually (ge_mem_nhds hi)]
    with i c ch lo cap
  refine c.some.offer fair hot hs.le ep hd spare ch (Nat.lt_succ_self _) cap ?_ ?_
    ((div_lt_iff₀ hd).mp hm).le
  · rw [hd']
    exact (min_le_right ..).trans (mul_le_mul_of_nonneg_right lo hη.le)
  · rw [hd', mul_comm (n:ℝ)]
    exact (le_div_iff₀ hn).mp (min_le_left ..)

end Saddle
end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm
