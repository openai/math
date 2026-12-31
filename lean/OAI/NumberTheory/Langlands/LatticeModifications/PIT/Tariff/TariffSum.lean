module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tariff.TariffFoot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TariffJar
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.PayPrefix
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dyed

/-!
# Aggregating debt from year tariffs

Profile of blend on marked tests. An invoice applies to every
term that might get picked out of a packet, thus converts to
this profile.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology
open scoped Ac

variable {I D : Type} {M : Machine I} {s : Station I} {p : Lamps M}

namespace Tariff
variable {A B : I → Tokens} {x : Qty} {m : I → Marker}
    {e b z : ∀ i, Slip M i}
    {q : Sheet M.N D} {P Q S : Plate p}

/-- A local bill. -/
structure Bill (s : Station I) (x : Qty) (q : Sheet M.N D) (P Q S : Plate p) :
    Prop extends s.Adjusted where
  parcel : FreeParcel s q
  white : s.F.White (x+q.tag.width)
  free : OrdFree s x P
  blend (A B : I → Tokens) (m : I → Marker) :
    OrdMark s x A m → s.Open A → RootOf s B q.box → Fits s A m B →
    Ble s p m
      (fun i => P.product Q i (A i) (B i) (A i ∪ B i))
      (fun i => S.cut i (A i ∪ B i))
  start : Tight s x x P P
  finish : Tight s (x+q.tag.width) (x+q.tag.width) S S
  wealth : Wealth M
  full : ∀ i, (p i).Full

theorem extra (h : FreeParcel s q) (g : Picks s.U q.box.words B) : Extra s q.tag.width B :=
  ⟨h.allowed.mono g.use, h.regular.mono g.use, h.approaches.congr (by
    filter_upwards [g,h.term] with i ⟨j,v⟩ u
    rw [← v]
    exact (u j).2.symm)⟩

variable (h : Bill s x q P Q S) (a : Site s x A m)
    (f : Fits s A m q.box.use) (u : Auth s A e)
include h a f u

theorem ticket (g : Picks s.U q.box.words B) (v : Auth s B b)
    (k : Auth s (addenda A B) z) :
    Tendsto (fun i => cellDebt P Q S (A i) (B i) (e i) (b i) (z i) / s.unit m i)
      s.U.f (𝓝 0) := by
  have d := h.toAdjusted
  have ar := a.root d u
  have oa := a.ord d u
  have y := extra h.parcel g
  have y' := y.root v
  have fb := fits_right f g.use
  have fl := fits_left fb (base_sub u)
  have fr := fits_right fl (base_sub v)
  have s₁ := ar.more d y' h.white fr
  have s₂ := ar.more d y h.white fl
  have s₃ := a.more d y h.white fb
  have t₁ := plainAuth M (s:=s) (A:=addenda (base e) (base b)) (by
    exact (oa.more fr y'.allowed y'.app (base_plain v) s₁.trim).plain)
  obtain ⟨_,t₂⟩ := s₂.auth h.wealth
  have root : RootOf s (base b) q.box := by
    filter_upwards [v,g] with i t ⟨j,n⟩
    exact ⟨j, by change Principal (q.box.words i j) _; rw [n]; exact t.principal⟩
  have p₂ := fee_push s₁ s₂ h.finish h.full (fun i => (b i).fee) (by
    filter_upwards [v,fl.disj] with i t l
    exact grade (cat_left t l)) t₁ t₂
  rw [note_plain] at p₂
  have p₃ := fee_push s₂ s₃ h.finish h.full (fun i => (e i).fee) (by
    filter_upwards [u,fb.disj] with i t l
    exact grade (cat_right t l)) t₂ k
  exact ((((h.blend _ _ m oa ar.use root fr).along_push _).routed p₂).along_push _).routed p₃

variable {r : Receipts M q.box} {t : Receipts M ((Batch.text M A).mul q.box)}
    (v : Receipts.Valid s.U r) (k : Receipts.Valid s.U t)
include v k

omit a u v k in
theorem clean :
    ∀ᶠ i in s.U.f, Good (q.box i) ∧ (∀ j, Disjoint (A i) (L (q.box i) j)) := by
  filter_upwards [f.disj,h.parcel.clean] with i df g
  exact ⟨g,fun j => df.mono_right (q.box.subset_use i j)⟩

theorem uniformDebt (δ : ℝ) (pos : 0 < δ) :
    ∀ᶠ i in s.U.f, ∀ j,
      cellDebt P Q S (A i) (L (q.box i) j) (e i) (r i j) (t i ((),j)) / s.unit m i ≤ δ := by
  let (i : I) : Nonempty (Slip M i) := ⟨⟨∅,∅,0⟩⟩
  refine Picks.transfer (fun i j => (q.box.words i j,r i j,t i ((),j)))
    (fun i z => cellDebt P Q S (A i) z.1 (e i) z.2.1 z.2.2 / s.unit m i ≤ δ) ?_
  intro z pick
  let B i := (z i).1
  have g : Picks s.U q.box.words B :=
    pick.mono fun _ ⟨j,d⟩ => ⟨j,congrArg Prod.fst d⟩
  have v' : Auth s B (fun i => (z i).2.1) := by
    filter_upwards [pick,v] with i ⟨j,d⟩ n
    unfold B
    rw [← d]
    exact n j
  have k' : Auth s (addenda A B) (fun i => (z i).2.2) := by
    filter_upwards [pick,k,clean h f] with i ⟨j,d⟩ n ⟨ok,w⟩
    have eq := (bakeDial ok w).wd j
    change (z i).2.2.Valid (A i ∪ (z i).1)
    rw [← d]
    change (t i ((),j)).Valid (A i ∪ L (q.box i) j)
    rw [← eq]
    exact n _
  exact (ticket h a f u g v' k').eventually (ge_mem_nhds pos)

theorem debtSum :
    Tendsto (fun i =>
      (∑ j, cellDebt P Q S (A i) (L (q.box i) j) (e i) (r i j) (t i ((),j)) *
        (M.bench i).rank (W (q.box i) j)) / s.unit m i) s.U.f (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ l => .of_forall fun i =>
    l.trans_le (div_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Lamp.gap_nonneg ..) ((M.bench i).rank_nonneg _)) (s.unit_pos m i).le),
    fun ε d => ?_⟩
  obtain ⟨w,mass⟩ := h.parcel.bound
  let c := max w 0 + 1
  have pos : 0 < c := add_pos_of_nonneg_of_pos (le_max_right ..) one_pos
  filter_upwards [uniformDebt h a f u v k (ε/c) (div_pos d pos),mass] with i b l
  rw [div_eq_mul_inv,Finset.sum_mul]
  calc
    _ ≤ ε/c * weight M q.box i := by
      unfold weight
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_right_comm, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (b j) ((M.bench i).rank_nonneg _)
    _ < ε/c * c := mul_lt_mul_of_pos_left
      ((l.trans (le_max_left ..)).trans_lt (lt_add_one _)) (div_pos d pos)
    _ = ε := div_mul_cancel₀ _ pos.ne'

end Tariff

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
