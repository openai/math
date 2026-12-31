module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Joint.Survey.Input
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Joint.Cells

/-!
# Approximating a joint offset mask
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Joint

open LocalRank PressureRoots Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {w : Piece l} {a : Trial w}


namespace Survey

open _root_.MeasureTheory

local notation "μ" => Offset.Haar S.n F S.b

variable {D : Survey a} {m : D.Mask}

abbrev Tile (D : Survey a) :=
  Σ _c : D.Centers, D.Slot → Jordan μ

@[expose] def patch (q : Tile D) : D.Mask :=
  fun c => {g | q.1 = c ∧ g ∈ brick q.2}

@[expose] def cost (q : Tile D) : ℝ :=
  ∏ k, (μ).real (q.2 k)

lemma cost_nonneg (q : Tile D) : 0 ≤ cost q :=
  Finset.prod_nonneg fun _ _ => measureReal_nonneg

lemma domain_tiles (s : Finset D.Tile) {d pin i x}
    (hx : x ∈ D.domain (s.sup patch) d pin i) :
    ∃ q ∈ s, x ∈ D.domain (patch q) d pin i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty] at hx
    obtain ⟨c,g,h,_⟩ := hx
    exact h.elim
  | @insert q s _ ih =>
    rw [Finset.sup_insert, domain_sup] at hx
    rcases hx with hx|hx
    · exact ⟨q,Finset.mem_insert_self ..,hx⟩
    obtain ⟨_,h,b⟩ := ih hx
    exact ⟨_,Finset.mem_insert_of_mem h,b⟩

lemma ambient_valid (D : Survey a) : D.Valid D.ambient :=
  ⟨le_rfl,fun _ => null_pi μ (fun _ => Patch.compact _) (fun _ => Patch.null _)⟩

private lemma compact (c) : IsCompact (closure (D.ambient c)) := by
  rw [ambient,closure_pi_set]
  exact isCompact_univ_pi fun _ => Patch.compact _

lemma Valid.rest (h : D.Valid m) : D.Valid (D.ambient \ m) := by
  refine ⟨sdiff_le,fun c => measure_mono_null (frontier_inter_subset (D.ambient c) (m c)ᶜ)
    (measure_union_null (measure_mono_null Set.inter_subset_left (D.ambient_valid.null c))
      (measure_mono_null Set.inter_subset_right ?_))⟩
  rw [frontier_compl,h.null]

lemma Valid.area_rest (h : D.Valid m) :
    D.area (D.ambient \ m) = D.area D.ambient - D.area m := by
  unfold area
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have fin := (measure_mono («μ» := D.vol) (h.sub c)).trans_lt
    ((measure_mono subset_closure).trans_lt (compact c).measure_lt_top)
  change (D.vol (D.ambient c \ m c)).toReal = _
  rw [measure_sdiff (h.sub c) (nullMeasurableSet_of_null_frontier (h.null c)) fin.ne,
    ENNReal.toReal_sub_of_le (measure_mono (h.sub c))]
  · rfl
  · exact ((measure_mono subset_closure).trans_lt (compact c).measure_lt_top).ne

lemma area_ambient :
    D.area D.ambient = ∏ b, (D.bouquet b).area (w.badges b) := by
  let f (k : D.Slot) (p) := (μ).real ((D.bunch k.2).mask p)
  calc
    _ = ∑ c : D.Centers, ∏ k, f k (c k) := by
      simp [area, vol, ambient, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, f]
    _ = ∏ k : D.Slot, ∑ p, f k p := (Fintype.prod_sum f).symm
    _ = _ := by
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun b _ => ?_
      change (∏ k : D.Slots b, ((D.bouquet b).slot k).area) =
        ∏ k ∈ (w.badges b).slots, ((D.bouquet b).slot k).area
      rw [← D.slot_eq, ← Finset.prod_attach (D.slots b)]
      rfl

lemma Valid.cover (h : D.Valid m) {ε : ℝ} (hε : 0 < ε) :
    ∃ G B : Finset D.Tile,
      G.sup patch ≤ m ∧ m ≤ G.sup patch ⊔ B.sup patch ∧
      G.sum cost ≤ D.area m ∧ B.sum cost ≤ ε := by
  let n : ℝ := Fintype.card D.Centers
  have hn : 0 < n+1 := by unfold n; positivity
  choose g b lo small sub cov using fun c => sandwich μ
    ((compact c).of_isClosed_subset isClosed_closure (closure_mono (h.sub c))) (h.null c)
    (div_pos hε hn)
  refine ⟨Finset.univ.sigma g,Finset.univ.sigma b, Finset.sup_le ?_, ?_, ?_, ?_⟩
  · rintro ⟨c,q⟩ mem _ _ ⟨rfl,hr⟩
    exact sub _ _ (Finset.mem_sigma.mp mem).2 hr
  · intro c x hx
    rcases cov c hx with h|h
    · obtain ⟨q,hq,hx⟩ := Set.mem_iUnion₂.mp h
      exact Or.inl (Finset.le_sup (f := patch) (b := ⟨c,q⟩)
        (Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hq⟩) c ⟨rfl,hx⟩)
    · obtain ⟨q,hq,hx⟩ := Set.mem_iUnion₂.mp h
      exact Or.inr (Finset.le_sup (f := patch) (b := ⟨c,q⟩)
        (Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hq⟩) c ⟨rfl,hx⟩)
  · rw [Finset.sum_sigma]
    exact Finset.sum_le_sum fun c _ => lo c
  · rw [Finset.sum_sigma]
    refine (Finset.sum_le_sum fun c _ => (small c).le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_div_assoc, div_le_iff₀ hn]
    change n*ε ≤ ε*(n+1)
    linarith

end Survey
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Joint
