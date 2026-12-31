module

public import OAI.NumberTheory.Langlands.Price.Complete
public import OAI.NumberTheory.Langlands.Price.SeqDefs
public import OAI.NumberTheory.Langlands.DG.SeqTri

/-!
# Summit convergence implies (co)limit

Following P4 (seal). For mass-null sequences the vanishing
error argument works without assuming summable costs of transitions:
we use completeness on a fast subsequence of the auxiliary extensions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits Filter Topology DG

section

variable {ι : Type*} {C : TriCat.{0}} {P : Price C} {X Y Z : ι → C}

lemma Bounded.loop (h : P.Bounded Y) (t : ∀ i, C.susp (X i) (Y i)) : P.Bounded X := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a-1,b-1, fun i => ⟨(P.high_susp (t i)).mp ?_, (P.low_susp (t i)).mp ?_⟩⟩
  · rw [sub_add_cancel]; exact (h i).1
  · rw [sub_add_cancel]; exact (h i).2

lemma Bounded.cone (hx : P.Bounded X) (hy : P.Bounded Y)
    (t : ∀ i, C.ext (X i) (Y i) (Z i)) : P.Bounded Z := by
  choose S s using fun i => C.exists_susp (X i)
  exact hy.ext (hx.susp s) fun i => (t i).rot (s i)

lemma Bounded.fiber (hy : P.Bounded Y) (hz : P.Bounded Z)
    (t : ∀ i, C.ext (X i) (Y i) (Z i)) : P.Bounded X := by
  choose S s using fun i => C.exists_loop (Z i)
  exact (hz.loop s).ext hy fun i => (t i).rot' (s i)

lemma tendsto_comp_cost {l : Filter ι} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    (hf : Tendsto (fun i => P.cost (f i)) l (𝓝 0))
    (hg : Tendsto (fun i => P.cost (g i)) l (𝓝 0)) :
    Tendsto (fun i => P.cost (f i ≫ g i)) l (𝓝 0) :=
  squeeze_zero (fun _ => P.cost_nonneg _) (fun _ => P.cost_comp_le _ _) (by simpa using hf.add hg)

end

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat}

lemma positive_summable : ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ Summable ε :=
  ⟨fun i => (1/2:ℝ)^i, fun _ => by positivity,
    summable_geometric_of_lt_one (by norm_num) (by norm_num)⟩

section Direct

variable {X Y Z : Diag seq D}

lemma bounded_seq (P : Price D.triCat) (hx : seq.IsConst X) : P.Bounded X.ob :=
  (P.bounded_const (X.ob 0)).of_iso fun i => ⟨@asIso _ _ _ _ _ (hx.go (Nat.zero_le i))⟩

private lemma seq_conv_of_cone (hx : P.Bounded X.ob) (A : D.Obj)
    (g : ∀ i : ℕ, X.ob i ⟶ A) (comm : ∀ i, X.step i ≫ g (i+1) = g i)
    (t : Tendsto (fun i => P.cost (g i)) atTop (𝓝 0)) :
    ∃ Y, ∃ g : X ⟶ Y, P.SeqConv g := by
  obtain ⟨j, hj⟩ := seq.to_const X A g comm
  refine ⟨_, j, seq.isConst_const A, hx, ?_⟩
  simpa only [hj]

lemma DirectComplete.seqConv (h : P.DirectComplete) (hx : P.SeqSummit X) :
    ∃ Y, ∃ g : X ⟶ Y, P.SeqConv g := by
  obtain ⟨A, g, comm, t⟩ := h hx
  exact seq_conv_of_cone hx.bounded A g comm t

lemma DirectComplete.seq_cauchy (h : P.DirectComplete) (hx : P.Bounded X.ob)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop, ∀ ⦃j⦄ (le : i ≤ j), P.cost (X.go le) < ε) :
    ∃ Y, ∃ g : X ⟶ Y, P.SeqConv g := by
  obtain ⟨ε, pos, sm⟩ := positive_summable
  obtain ⟨k, mk, est⟩ := extraction_forall_of_eventually fun n => hc _ (pos n)
  have idk (n : ℕ) : n ≤ k n := mk.id_le _
  have sk (n : ℕ) : k n ≤ k (n+1) := mk.monotone (Nat.le_succ n)
  have summ : P.DirectSummit (fun n => X.ob (k n)) (fun n => X.go (sk n)) :=
    ⟨hx.comp k, Summable.of_nonneg_of_le (fun _ => P.cost_nonneg _) (fun n => (est n (sk n)).le) sm⟩
  obtain ⟨A, a, comm, t⟩ := h summ
  have cocone (i : ℕ) :
      X.step i ≫ (X.go (idk (i+1)) ≫ a (i+1)) = X.go (idk i) ≫ a i := by
    rw [← comm i, ← X.go_succ, X.go_go_assoc, X.go_go_assoc]
  refine seq_conv_of_cone hx A (fun i => X.go (idk i) ≫ a i) cocone ?_
  have u : Tendsto (fun i => P.cost (X.go (idk i))) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun _ r => .of_forall fun _ => r.trans_le (P.cost_nonneg _), ?_⟩
    intro e he
    filter_upwards [hc e he] with i b using b (idk i)
  exact tendsto_comp_cost u t

lemma SeqConv.isIso_of_isConst {f : X ⟶ Y} (hf : P.SeqConv f)
    (hx : seq.IsConst X) : IsIso f := by
  refine seq.isIso fun i => P.cost_eq_zero_iff.mp ?_
  refine tendsto_nhds_unique tendsto_const_nhds (hf.error.congr' ?_)
  filter_upwards [eventually_ge_atTop (α := ℕ) i] with j hj
  have := hx.go hj
  have := hf.isConst.go hj
  change P.cost (atV f j) = P.cost (atV f i)
  rw [← P.cost_iso_comp (X.go hj), seq.go_naturality, P.cost_comp_iso]

lemma DirectComplete.isNull (h : P.DirectComplete) (hx : P.MassNull X.ob) :
    seq.IsNull X := by
  intro Y hy f
  obtain ⟨Z, g, t⟩ := (seq ⤇ D).triCat.cone f
  have hb : P.Bounded Z.ob := hx.bounded.cone (P.bounded_seq hy) fun i => (t.vertex i).ext
  have sm : Tendsto (fun i : ℕ => P.cost (atV g i)) atTop (𝓝 0) := by
    simp only [P.cost_eq' (t.vertex _)]
    exact hx.small
  have cauchy (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i : ℕ in atTop, ∀ ⦃j⦄ (le : i ≤ j), P.cost (Z.go le) < ε := by
    obtain ⟨n, a⟩ := eventually_atTop.1 (sm.eventually (gt_mem_nhds (half_pos he)))
    filter_upwards [eventually_ge_atTop n] with i hi
    intro j le
    have := hy.go le
    refine (P.cost_right_le (atV g i) _).trans_lt ?_
    rw [← seq.go_naturality, P.cost_iso_comp]
    exact (add_lt_add (a i hi) (a j (hi.trans le))).trans_eq (add_halves ε)
  obtain ⟨W, j, hj⟩ := h.seq_cauchy hb cauchy
  have conv : P.SeqConv (g ≫ j) := by
    refine ⟨hj.isConst, P.bounded_seq hy, ?_⟩
    simp only [atV_comp]
    exact tendsto_comp_cost sm hj.error
  have := conv.isIso_of_isConst hy
  rw [← Category.comp_id f, ← IsIso.hom_inv_id (g ≫ j),
    ← Category.assoc, ← Category.assoc, t.comp, zero_comp, zero_comp]

lemma seqConv_iff {f : X ⟶ Y} {g : Y ⟶ Z} (t : (seq ⤇ D).triCat.tri f g) :
    P.SeqConv f ↔ seq.IsConst Y ∧ P.MassNull Z.ob := by
  constructor
  · rintro ⟨hy, hx, h⟩
    simp only [P.cost_eq (t.vertex _)] at h
    exact ⟨hy, hx.cone (P.bounded_seq hy) fun i => (t.vertex i).ext, h⟩
  · rintro ⟨hy, hz⟩
    refine ⟨hy, (P.bounded_seq hy).fiber hz.bounded fun i => (t.vertex i).ext, ?_⟩
    simpa only [P.cost_eq (t.vertex _)] using hz.small

lemma SeqConv.isColim {f : X ⟶ Y} (hf : P.SeqConv f) (h : P.DirectComplete) : seq.IsColim f := by
  obtain ⟨_,_,t⟩ := (seq ⤇ D).triCat.cone f
  exact (seq.isColim_iff t).mpr ⟨hf.isConst, h.isNull ((seqConv_iff t).mp hf).2⟩

lemma SeqConv.of_isColim {f : X ⟶ Y} {g : X ⟶ Z} (hf : P.SeqConv f)
    (h : P.DirectComplete) (hg : seq.IsColim g) : P.SeqConv g := by
  obtain ⟨e, he⟩ := (hf.isColim h).uniq hg
  refine ⟨hg.isConst, hf.bounded, ?_⟩
  simpa only [← he, atV_comp, P.cost_comp_iso] using hf.error

lemma SeqSummit.conv_iff {f : X ⟶ Y} (hx : P.SeqSummit X) (h : P.DirectComplete) :
    P.SeqConv f ↔ seq.IsColim f := by
  obtain ⟨_,_,hg⟩ := h.seqConv hx
  exact ⟨(·.isColim h), hg.of_isColim h⟩

end Direct

section Inverse

variable {X Y Z : Diag twr D}

lemma bounded_twr (P : Price D.triCat) (hx : twr.IsConst X) : P.Bounded X.ob :=
  (P.bounded_const (X.ob 0)).of_iso fun i => ⟨(@asIso _ _ _ _ _ (hx.down (Nat.zero_le i))).symm⟩

private lemma twr_conv_of_cone (hx : P.Bounded X.ob) (A : D.Obj)
    (g : ∀ i : ℕ, A ⟶ X.ob i) (comm : ∀ i, g (i+1) ≫ X.back i = g i)
    (t : Tendsto (fun i => P.cost (g i)) atTop (𝓝 0)) :
    ∃ Y, ∃ g : Y ⟶ X, P.TwrConv g := by
  obtain ⟨j, hj⟩ := twr.from_const X A g comm
  refine ⟨_, j, twr.isConst_const A, hx, ?_⟩
  simpa only [hj]

lemma InverseComplete.twrConv (h : P.InverseComplete) (hx : P.TwrSummit X) :
    ∃ Y, ∃ g : Y ⟶ X, P.TwrConv g := by
  obtain ⟨A, g, comm, t⟩ := h hx
  exact twr_conv_of_cone hx.bounded A g comm t

lemma InverseComplete.twr_cauchy (h : P.InverseComplete) (hx : P.Bounded X.ob)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop, ∀ ⦃j⦄ (le : i ≤ j), P.cost (X.down le) < ε) :
    ∃ Y, ∃ g : Y ⟶ X, P.TwrConv g := by
  obtain ⟨ε, pos, sm⟩ := positive_summable
  obtain ⟨k, mk, est⟩ := extraction_forall_of_eventually fun n => hc _ (pos n)
  have idk (n : ℕ) : n ≤ k n := mk.id_le _
  have sk (n : ℕ) : k n ≤ k (n+1) := mk.monotone (Nat.le_succ n)
  have summ : P.InverseSummit (fun n => X.ob (k n)) (fun n => X.down (sk n)) :=
    ⟨hx.comp k, Summable.of_nonneg_of_le (fun _ => P.cost_nonneg _) (fun n => (est n (sk n)).le) sm⟩
  obtain ⟨A, a, comm, t⟩ := h summ
  have cocone (i : ℕ) :
      (a (i+1) ≫ X.down (idk (i+1))) ≫ X.back i = a i ≫ X.down (idk i) := by
    rw [← comm i, ← X.down_succ, Category.assoc, X.down_down, Category.assoc, X.down_down]
  refine twr_conv_of_cone hx A (fun i => a i ≫ X.down (idk i)) cocone ?_
  have u : Tendsto (fun i => P.cost (X.down (idk i))) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun _ r => .of_forall fun _ => r.trans_le (P.cost_nonneg _), ?_⟩
    intro e he
    filter_upwards [hc e he] with i b using b (idk i)
  exact tendsto_comp_cost t u

lemma TwrConv.isIso_of_isConst {f : Y ⟶ X} (hf : P.TwrConv f)
    (hx : twr.IsConst X) : IsIso f := by
  refine twr.isIso fun i => P.cost_eq_zero_iff.mp ?_
  refine tendsto_nhds_unique tendsto_const_nhds (hf.error.congr' ?_)
  filter_upwards [eventually_ge_atTop (α := ℕ) i] with j hj
  have := hx.down hj
  have := hf.isConst.down hj
  change P.cost (atV f j) = P.cost (atV f i)
  rw [← P.cost_comp_iso (atV f j) (X.down hj), ← twr.down_naturality, P.cost_iso_comp]

lemma InverseComplete.isNull (h : P.InverseComplete) (hx : P.MassNull X.ob) :
    twr.IsNull X := by
  intro Y hy f
  obtain ⟨Z, g, t⟩ := (twr ⤇ D).triCat.fiber f
  have hb : P.Bounded Z.ob := (P.bounded_twr hy).fiber hx.bounded fun i => (t.vertex i).ext
  have sm : Tendsto (fun i : ℕ => P.cost (atV g i)) atTop (𝓝 0) := by
    simp only [P.cost_eq (t.vertex _)]
    exact hx.small
  have cauchy (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i : ℕ in atTop, ∀ ⦃j⦄ (le : i ≤ j), P.cost (Z.down le) < ε := by
    obtain ⟨n, a⟩ := eventually_atTop.1 (sm.eventually (gt_mem_nhds (half_pos he)))
    filter_upwards [eventually_ge_atTop n] with i hi
    intro j le
    have := hy.down le
    refine (P.cost_left_le _ (atV g i)).trans_lt ?_
    rw [twr.down_naturality, P.cost_comp_iso]
    exact (add_lt_add (a j (hi.trans le)) (a i hi)).trans_eq (add_halves ε)
  obtain ⟨W, j, hj⟩ := h.twr_cauchy hb cauchy
  have conv : P.TwrConv (j ≫ g) := by
    refine ⟨hj.isConst, P.bounded_twr hy, ?_⟩
    simp only [atV_comp]
    exact tendsto_comp_cost hj.error sm
  have := conv.isIso_of_isConst hy
  rw [← Category.id_comp f, ← IsIso.inv_hom_id (j ≫ g),
    Category.assoc, Category.assoc, t.comp, comp_zero, comp_zero]

lemma twrConv_iff {f : Y ⟶ X} {g : Z ⟶ Y} (t : (twr ⤇ D).triCat.tri g f) :
    P.TwrConv f ↔ twr.IsConst Y ∧ P.MassNull Z.ob := by
  constructor
  · rintro ⟨hy, hx, h⟩
    simp only [P.cost_eq' (t.vertex _)] at h
    exact ⟨hy, (P.bounded_twr hy).fiber hx fun i => (t.vertex i).ext, h⟩
  · rintro ⟨hy, hz⟩
    refine ⟨hy, hz.bounded.cone (P.bounded_twr hy) fun i => (t.vertex i).ext, ?_⟩
    simpa only [P.cost_eq' (t.vertex _)] using hz.small

lemma TwrConv.isLim {f : Y ⟶ X} (hf : P.TwrConv f) (h : P.InverseComplete) : twr.IsLim f := by
  obtain ⟨_,_,t⟩ := (twr ⤇ D).triCat.fiber f
  exact (twr.isLim_iff t).mpr ⟨hf.isConst, h.isNull ((twrConv_iff t).mp hf).2⟩

lemma TwrConv.of_isLim {f : Y ⟶ X} {g : Z ⟶ X} (hf : P.TwrConv f)
    (h : P.InverseComplete) (hg : twr.IsLim g) : P.TwrConv g := by
  obtain ⟨e, he⟩ := hg.uniq (hf.isLim h)
  refine ⟨hg.isConst, hf.bounded, ?_⟩
  simpa only [← he, atV_comp, P.cost_iso_comp] using hf.error

lemma TwrSummit.conv_iff {f : Y ⟶ X} (hx : P.TwrSummit X) (h : P.InverseComplete) :
    P.TwrConv f ↔ twr.IsLim f := by
  obtain ⟨_,_,hg⟩ := h.twrConv hx
  exact ⟨(·.isLim h), hg.of_isLim h⟩

end Inverse

end OAI.NumberTheory.Langlands.Price
