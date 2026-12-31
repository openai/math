module

public import OAI.NumberTheory.Langlands.Meter.Split
public import OAI.NumberTheory.Langlands.Meter.Read
public import OAI.NumberTheory.Langlands.ScoreRealize

/-!
# Scores from meters

One can use the full algebra of grid realizations on a common label:
see `Read.realizes`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Meter

open Filter MeasureTheory Set

variable {α : Type*} [CompleteLattice α] [Ranked α] [CutOK α]
  {Ω : Type*} [MeasurableSpace Ω]

/-- Forget decomposition on non-upper events. -/
def gridOf [Preorder Ω] (p : Meter α Ω) : Grid Ω α :=
  Grid.of p.measure p.cell
    (fun hs ht ↦ p.cell_union hs.meas ht.meas)
    (fun hs ht ↦ p.cell_inter hs.meas ht.meas) p.cell_univ
    (fun hs ↦ by rw [p.measureReal_apply hs.meas, rk_bot, sub_zero])

theorem cut_gridOf [Preorder Ω] (p : Meter α Ω) {s} (hs : UpperEvent s) :
    p.gridOf.cut s = p.cell s := Grid.cut_of _ _ _ _ _ _ hs

@[simp] theorem law_gridOf [Preorder Ω] (p : Meter α Ω) :
    p.gridOf.law = p.measure := rfl

/-- Score from a real-valued label. -/
def score (m : Meter α ℝ) : Score α :=
  m.gridOf.score id measurable_id monotone_id

def negScore (m : Meter α ℝ) : Score α :=
  (m.map (-·) measurable_neg).score

variable (m : Meter α ℝ)

@[simp] theorem ge_score (t : ℝ) : m.score.ge t = m.cell (Ici t) :=
  m.cut_gridOf (.Ici _)

@[simp] theorem gt_score (t : ℝ) : m.score.gt t = m.cell (Ioi t) :=
  ((m.gridOf.realizes_score _ measurable_id monotone_id).cut_gt _).symm.trans
    (m.cut_gridOf (.Ioi _))

@[simp] theorem ge_negScore (t : ℝ) : m.negScore.ge t = m.cell (Iic (-t)) := by
  rw [negScore, ge_score, cell_map _ measurableSet_Ici]
  congr 1
  ext
  simp only [mem_preimage, mem_Ici, mem_Iic]
  constructor <;> intro <;> linarith

@[simp] theorem gt_negScore (t : ℝ) : m.negScore.gt t = m.cell (Iio (-t)) := by
  rw [negScore, gt_score, cell_map _ measurableSet_Ioi]
  congr 1
  ext
  simp only [mem_preimage, mem_Ioi, mem_Iio]
  constructor <;> intro <;> linarith

theorem ext_score {m n : Meter α ℝ} (h : m.score = n.score) (h' : m.negScore = n.negScore) :
    m = n := by
  apply ext_of_generateFrom (borel_eq_generateFrom_Ici ℝ).symm
  rintro _ ⟨t,rfl⟩
  constructor
  · rw [← ge_score, ← ge_score, h]
  · simpa using congrArg (fun F ↦ Score.gt F (-t)) h'

theorem splits_score_iff {x : α} :
    m.Splits x ↔ ∀ t, Binary (m.score.ge t) (m.negScore.gt (-t)) x := by
  simp only [ge_score, gt_negScore, neg_neg, ← compl_Ici]
  exact ⟨fun h _ ↦ h.binary measurableSet_Ici, fun h ↦
    splits_of_generateFrom (borel_eq_generateFrom_Ici ℝ).symm
      (by rintro _ ⟨t,rfl⟩; exact h t)⟩

variable {m} {p : Meter α Ω} {f : Ω → ℝ}

theorem Read.realizesOf [Preorder Ω] (h : p.Read m f) (hm : Monotone f) :
    p.gridOf.Realizes m.score f := by
  refine ⟨h.measurable, hm, fun t ↦ ?_⟩
  rw [ge_score, h.cell_eq measurableSet_Ici, cut_gridOf p (.ge h.measurable hm _)]
  rfl

/-- Endow a meter's sample space with discrete **order** (not σ-algebra!).
This lets us view it as a grid with no change to measures or cuts. -/
def Sample (Ω : Type*) := Ω

instance : MeasurableSpace (Sample Ω) := inferInstanceAs (MeasurableSpace Ω)

instance {Ω : Type*} : PartialOrder (Sample Ω) where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

def grid (p : Meter α Ω) : Grid (Sample Ω) α :=
  gridOf (Ω := Sample Ω) p

theorem measure_grid (p : Meter α Ω) :
    (show Measure Ω from p.grid.law) = p.measure := rfl

theorem cut_grid (p : Meter α Ω) {s} (hs : MeasurableSet s) :
    p.grid.cut s = p.cell s :=
  cut_gridOf (Ω := Sample Ω) p ⟨hs, fun _ _ h ↦ (show _ = _ from h) ▸ id⟩

/-- Apply grid score algebra to any family of random variables read together.
The grid law is definitionally `p.measure`. -/
theorem Read.realizes (h : p.Read m f) :
    p.grid.Realizes m.score f :=
  Read.realizesOf (Ω := Sample Ω) h (fun _ _ h ↦ le_of_eq (congrArg f h))

theorem Read.realizes_neg (h : p.Read m f) :
    p.grid.Realizes m.negScore (fun x ↦ -f x) :=
  (h.map _ measurable_neg).realizes

variable (m)

@[simp] theorem score_add_negScore : m.score + m.negScore = 0 :=
  ((m.read_self.realizes.add m.read_self.realizes_neg).eq_iff m.grid.realizes_zero).mpr
    (.of_forall fun _ ↦ add_neg_cancel _)

variable {m} in
theorem Joint.score_eq_iff {n : Meter α ℝ} (h : m.Joint n) :
    m.score = n.score ↔ m = n :=
  (h.left.realizes.eq_iff h.right.realizes).trans (h.left.eq_iff h.right).symm

end OAI.NumberTheory.Langlands.Meter

namespace OAI.NumberTheory.Langlands.Grid

open Filter MeasureTheory Set MeasurableSpace

variable {α : Type*} [CompleteLattice α] [Ranked α] [CutOK α]
  {Ω S T : Type*} [Preorder Ω] [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  {G : Grid Ω α}

/-- Read a meter on a grid. All events in this variable are upper (mod null sets). -/
structure ReadMeter (G : Grid Ω α) (m : Meter α S) (f : Ω → S) : Prop where
  meas : Measurable f
  upper : ∀ s, MeasurableSet s → ∃ t, UpperEvent t ∧ f ⁻¹' s =ᵐ[G.law] t
  cell_eq : ∀ {s t}, MeasurableSet s → UpperEvent t → f ⁻¹' s =ᵐ[G.law] t →
    m.cell s = G.cut t

variable {f : Ω → S}

theorem exists_readMeter (hf : Measurable f)
    (hu : ∀ s, MeasurableSet s → ∃ t, UpperEvent t ∧ f ⁻¹' s =ᵐ[G.law] t) :
    ∃ m : Meter α S, G.ReadMeter m f := by
  choose! u hu1 hu2 using (fun s hs ↦ hu s hs)
  let c s := G.cut (u s)
  have eq {s t} (hs : MeasurableSet s) (ht : UpperEvent t) (he : f ⁻¹' s =ᵐ[G.law] t) :
      c s = G.cut t :=
    G.cut_congr (hu1 _ hs) ht ((hu2 _ hs).symm.trans he)
  refine ⟨Meter.ofCell c (G.law.map f) ?_ ?_ ?_ ?_ ?_, hf, hu,
    fun hs ht he ↦ (Meter.cell_ofCell hs).trans (eq hs ht he)⟩
  · exact (eq .empty .empty .rfl).trans G.cut_empty
  · exact (eq .univ .univ .rfl).trans G.cut_univ
  · intro s t hs ht
    exact (eq (hs.inter ht) ((hu1 _ hs).inter (hu1 _ ht))
      ((hu2 _ hs).inter (hu2 _ ht))).trans (G.cut_inter (hu1 _ hs) (hu1 _ ht))
  · intro s t hs ht
    exact (eq (hs.union ht) ((hu1 _ hs).union (hu1 _ ht))
      ((hu2 _ hs).union (hu2 _ ht))).trans (G.cut_union (hu1 _ hs) (hu1 _ ht))
  · intro s hs
    unfold c
    rw [Measure.map_apply hf hs, measure_congr (hu2 _ hs), rk_bot, sub_zero,
      G.rk_cut (hu1 _ hs), ofReal_measureReal]

theorem exists_readMeter_of_generateFrom (hf : Measurable f) {C : Set (Set S)}
    (hC : generateFrom C = ‹MeasurableSpace S›)
    (hu : ∀ s ∈ C, (∃ t, UpperEvent t ∧ f ⁻¹' s =ᵐ[G.law] t) ∧
      (∃ t, UpperEvent t ∧ f ⁻¹' sᶜ =ᵐ[G.law] t)) :
    ∃ m : Meter α S, G.ReadMeter m f := by
  cases hC
  let := generateFrom C
  let p s := ∃ t, UpperEvent t ∧ f ⁻¹' s =ᵐ[G.law] t
  refine exists_readMeter hf fun s hs ↦
    (generateFrom_induction C (fun a _ ↦ p a ∧ p aᶜ) (fun a ha _ ↦ hu a ha) ?_ ?_ ?_ s hs).1
  · rw [compl_empty]
    exact ⟨⟨_,.empty,.rfl⟩, ⟨_,.univ,.rfl⟩⟩
  · intro a _ h; simpa using h.symm
  · intro a _ h
    constructor
    · choose t ht he using (fun i ↦ (h i).1)
      exact ⟨_,.iUnion ht, by rw [preimage_iUnion]; exact Filter.EventuallyEqSet.countable_iUnion he⟩
    · rw [compl_iUnion]
      choose t ht he using (fun i ↦ (h i).2)
      exact ⟨_,.iInter ht, by rw [preimage_iInter]; exact Filter.EventuallyEqSet.countable_iInter he⟩

namespace ReadMeter

variable {m : Meter α S} {n : Meter α T}

section
omit [CutOK α]

theorem unique (h : G.ReadMeter m f) {m'} (h' : G.ReadMeter m' f) : m = m' := by
  ext s hs
  obtain ⟨t,ht,he⟩ := h.upper s hs
  rw [h.cell_eq hs ht he, h'.cell_eq hs ht he]

theorem trans (h : G.ReadMeter m f) {g} (hn : m.Read n g) :
    G.ReadMeter n (fun x ↦ g (f x)) where
  meas := hn.measurable.comp h.meas
  upper _ hs := h.upper _ (hn.measurable hs)
  cell_eq hs ht he := (hn.cell_eq hs).trans (h.cell_eq (hn.measurable hs) ht he)

theorem splits_cut (h : G.ReadMeter m f) (s) : m.Splits (G.cut s) := by
  by_cases hs : UpperEvent s
  · intro t ht
    obtain ⟨u,hu,he⟩ := h.upper _ ht
    obtain ⟨v,hv,hd⟩ := h.upper _ ht.compl
    rw [h.cell_eq ht hu he, h.cell_eq ht.compl hv hd, ← G.cut_inter hs hu, ← G.cut_inter hs hv,
      ← G.cut_union (hs.inter hu) (hs.inter hv), ← inter_union_distrib_left]
    apply G.cut_congr (hs.inter (hu.union hv)) hs
    have huv := he.symm.union hd.symm
    rw [preimage_compl, union_compl_self] at huv
    simpa using (EventuallyEqSet.refl _ s).inter huv
  · rw [G.cut_invalid hs]
    exact m.splits_bot

theorem commute (h : G.ReadMeter m f) {g} (hn : G.ReadMeter n g) : m.Commute n := by
  intro s hs
  obtain ⟨t,ht,he⟩ := hn.upper _ hs
  rw [hn.cell_eq hs ht he]
  exact h.splits_cut t
end

theorem measure (h : G.ReadMeter m f) : m.measure = G.law.map f := by
  ext s hs
  obtain ⟨t,ht,he⟩ := h.upper _ hs
  rw [Measure.map_apply h.meas hs, m.measure_apply hs, h.cell_eq hs ht he, rk_bot,
    sub_zero, G.rk_cut ht, ofReal_measureReal, measure_congr he]

end ReadMeter

variable {F H : Score α} {x y : Ω → ℝ}

/-- If a pair of opposite scores live on a common grid, they
lie in its complemented part and encode a real label. -/
theorem Realizes.exists_meter (hx : G.Realizes F x) (hy : G.Realizes H y) (h : F + H = 0) :
    ∃ m : Meter α ℝ, m.score = F ∧ m.negScore = H ∧ G.ReadMeter m x := by
  have hxy := ((hx.add hy).eq_iff G.realizes_zero).mp h
  obtain ⟨m,hm⟩ := exists_readMeter_of_generateFrom (G := G) hx.meas
    (borel_eq_generateFrom_Ici ℝ).symm (by
      rintro _ ⟨t,rfl⟩
      rw [compl_Ici]
      refine ⟨⟨_,hx.event_ge t,.rfl⟩, ⟨_,hy.event_gt (-t),?_⟩⟩
      filter_upwards [hxy] with ω he
      change x ω + y ω = 0 at he
      exact propext (show x ω < t ↔ -t < y ω by constructor <;> intro <;> linarith))
  refine ⟨m, ?_, ?_, hm⟩
  · ext t
    rw [Meter.ge_score, hm.cell_eq measurableSet_Ici (hx.event_ge t) .rfl, hx.cut_ge]
  · ext t
    rw [Meter.ge_negScore, hm.cell_eq measurableSet_Iic (hy.event_ge t), hy.cut_ge]
    filter_upwards [hxy] with ω he
    change x ω + y ω = 0 at he
    exact propext (show x ω ≤ -t ↔ t ≤ y ω by constructor <;> intro <;> linarith)

theorem Realizes.readMeter {m : Meter α ℝ} (hx : G.Realizes m.score x)
    (hy : G.Realizes m.negScore y) : G.ReadMeter m x := by
  obtain ⟨n,hn,h',hr⟩ := hx.exists_meter hy m.score_add_negScore
  rwa [Meter.ext_score hn h'] at hr

theorem ReadMeter.prod {m : Meter α S} {n : Meter α T}
    (h : G.ReadMeter m f) {g} (hg : G.ReadMeter n g) :
    G.ReadMeter (m.prod n) (fun x ↦ (f x, g x)) := by
  obtain ⟨p,hp⟩ := exists_readMeter_of_generateFrom (G := G) (h.meas.prodMk hg.meas)
    Meter.generateFrom_prod_cylinders (by
      rintro _ (⟨s,hs,rfl⟩|⟨t,ht,rfl⟩)
      · exact ⟨h.upper _ hs,h.upper _ hs.compl⟩
      · exact ⟨hg.upper _ ht,hg.upper _ ht.compl⟩)
  rw [Meter.prod_unique ((hp.trans p.read_fst).unique h) ((hp.trans p.read_snd).unique hg)]
  exact hp

end OAI.NumberTheory.Langlands.Grid
