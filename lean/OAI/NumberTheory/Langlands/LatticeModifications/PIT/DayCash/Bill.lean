module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CostGap
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Cinder
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.GradeValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Clone

/-!
# Bare step bill to ordinary KS
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Fire Cube Finset Supply Filter

namespace DayCash

variable {I : Type} {n : ℕ} {i : I} {Y : Fin n → I → Tokens}

lemma fill_bot : fill Y ⊥ i = ∅ := by
  change ((univ.filter (fun _ => false = true)).biUnion _) = _
  simp

lemma fill_sub (v) : fill Y v i ⊆ full Y i := biUnion_subset_biUnion_of_subset_left _ (filter_subset ..)

lemma sub (j) : Y j i ⊆ full Y i :=
  fun _ x => mem_biUnion.mpr ⟨j,mem_univ _,x⟩

lemma fill_plain (v) (p : ∀ j, (Y j i).Plain) : (fill Y v i).Plain := by
  intro _ h
  obtain ⟨j,-,g⟩ := mem_biUnion.mp h
  exact p j _ g

lemma fill_step {A : Tokens} (a : Disjoint A (full Y i))
    (y : Pairwise (fun j k => Disjoint (Y j i) (Y k i)))
    {v v' : Vtx n} {j} (s : Step v v' j) :
    CatWords (A ∪ fill Y v i) (Y j i) (A ∪ fill Y v' i) := by
  refine ⟨disjoint_union_left.mpr ⟨a.mono_right (sub j),disjoint_left.mpr ?_⟩,?_⟩
  · intro _ p q
    obtain ⟨k,h,g⟩ := mem_biUnion.mp p
    have n : k ≠ j := by rintro rfl; simp [s.src] at h
    exact disjoint_left.mp (y n) g q
  · have e : univ.filter (fun k => v' k = true) =
        insert j (univ.filter (fun k => v k = true)) := by
      ext k
      by_cases e : k = j
      · simp [e,s.tgt]
      · simp [e,s.same k e]
    rw [Finset.union_assoc,fill,fill,e,biUnion_insert,union_comm (Y j i)]

variable {D : Type} {M : Machine I} {E : Battery M}
variable {s : Station I} {fee : Entry I D} {d : Deck s.U}

lemma bill (kit : ∀ᶠ i in s.U.f, d.kit i = s.K i)
    (setup : Schedule.SetUp s fee Y E)
    (plain : ∀ᶠ i in s.U.f, ∀ j, (Y j i).Plain)
    {x A m} (a : OrdMark s x A m) (fits : Fits s A m (full Y)) :
    ∀ᶠ i in s.U.f,
      SunBill (d.tray i) s.F (fee.year i) (fun v => A i ∪ fill Y v i)
        (fun j => Y j i) (m i) := by
  filter_upwards [a.allowed.valid,a.allowed.fits,a.plain,a.marked,
    setup.usage.valid,setup.usage.fits,kit,fits.disj,fits.before,setup.disj,plain,
    eventually_all.mpr setup.pay] with i k f p q u g e d b h j z
  rw [← e] at k q u b
  have w : A i ∪ fill Y ⊥ i = A i := by rw [fill_bot,union_empty]
  exact ⟨fun v => union_subset k ((fill_sub v).trans u),
    fun v => p.union (fill_plain v j),fun _ _ _ => fill_step d h,
    w.symm ▸ q.1,w.symm ▸ f,q.2,fun l => b.mono (sub l) (by rfl),
    fun l => (sub l).trans u,fun l => g.mono (sub l),z⟩


variable [AddCommGroup D]

theorem ks [GapKit]
    {p : Lamps M} (lp : ∀ i, (p i).Balanced)
    (valid : d.Valid) (kit : ∀ᶠ i in s.U.f, d.kit i = s.K i)
    {r : I → Vacuum.RateCard}
    (sync : ∀ᶠ i in s.U.f, Scale.Match s.F (d.kit i) (r i).scale (s.s i))
    (sorted : ∀ᶠ i in s.U.f, (r i).Sorted (d.tray i))
    {b : ∀ i, Book (M.N i) _root_.OAI.NumberTheory.Langlands.LatticeModifications.Badge}
    (wr : ∀ᶠ i in s.U.f, Written (d.tray i) (b i) (M.R i))
    {δ} (ashes : ∀ᶠ i in s.U.f, Ashes (d.epoch.inn i)
      ((d.tray i).shelf s.F) δ r (fun i => (p i).cost) b)
    {w : Qty} (ray : s.F.Sunray w) (height : δ * w.lit.card < n)
    {t : ℚ} (pos : 0 < t)
    (setup : Schedule.SetUp s (w.path (D:=D) t) Y E)
    {l : I → ℕ} {f : ∀ j, StepOp (Y j) E}
    (z : ∀ᶠ i in s.U.f, CashWind (M.R i) (p i).cost.rank (l i) _ (Forge.mixer f i))
    (x) :
    OrdKS s x (fun _ => (⊤ : Plate p)) (fun _ => ⊥) f := by
  have plain : ∀ᶠ i in s.U.f, ∀ j, (Y j i).Plain :=
    z.mono fun _ ⟨_,_,g⟩ j => (g j).steps.plain
  intro A m a fits k
  have g := bill kit setup plain a fits
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [cash_wind ashes valid sorted wr ray height pos g z (half_pos he),z,g,sync]
    with i earn ⟨_,runs,_⟩ g sy
  have u : 0 < s.unit m i := Scale.unit_pos ..
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg _ u.le)]
  · apply lt_of_le_of_lt _ (half_lt_self he)
    rw [div_le_iff₀ u,gap_cost (lp i) (grade_valid ..) g.sub g.step runs]
    have e := sy (m i) g.slots (g.fits.mono g.marked.subset) (g.marked.subset.trans (g.sub _))
    exact (earn k).trans_eq (congrArg _ e)
  · rw [(lp i).value]
    exact Length.nonneg ..

end DayCash
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
