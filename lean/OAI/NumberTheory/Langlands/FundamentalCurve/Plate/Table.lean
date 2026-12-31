module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.MorMetric
public import OAI.NumberTheory.Langlands.Meter.Basic

/-!
# Event projectors and lattice cells
-/

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Plate
open scoped Ac Classical

variable {C : Ac} {X : C} {M : Type} [MeasurableSpace M]
  {s t : Set M}

/-- Spectral resolution, finitary part. -/
structure Table (e : ∀ {s : Set M}, MeasurableSet s → Mor X X) : Prop where
  univ : e MeasurableSet.univ = aid _
  compl {s : Set M} (h : MeasurableSet s) : e h.compl = aid _ - e h
  inter {s t : Set M} (h : MeasurableSet s) (k : MeasurableSet t) :
    e (h.inter k) = e k ≫ₐ e h

namespace Table

variable {e : ∀ {s : Set M}, MeasurableSet s → Mor X X}
variable (T : Table e)
include T

theorem cong (eq : s = t) {h : MeasurableSet s} {k : MeasurableSet t} :
    e h = e k := by have := T; subst t; rfl

theorem idem (h : MeasurableSet s) : e h ≫ₐ e h = e h :=
  (T.inter h h).symm.trans (T.cong (inter_self _))

theorem empty : e MeasurableSet.empty = 0 := by
  rw [T.cong compl_univ.symm (k:=MeasurableSet.univ.compl),T.compl MeasurableSet.univ,T.univ,sub_self]

theorem comm (h : MeasurableSet s) (k : MeasurableSet t) :
    e h ≫ₐ e k = e k ≫ₐ e h := by
  rw [← T.inter,← T.inter]
  exact T.cong (inter_comm ..)

theorem mono (h : MeasurableSet s) (k : MeasurableSet t) (l : s ⊆ t) :
    e h ≫ₐ e k = e h := by
  rw [← T.inter]
  exact T.cong (inter_eq_self_of_subset_right l)

theorem diff (h : MeasurableSet s) (k : MeasurableSet t) (l : s ⊆ t) :
    e (k.inter h.compl) = e k - e h := by
  rw [T.inter k h.compl,T.compl h,Mor.sub_seq,Mor.aid_seq,T.mono h k l]

theorem union (h : MeasurableSet s) (k : MeasurableSet t) :
    e (h.union k) = e h + (e h.compl ≫ₐ e k) := by
  rw [← T.inter, T.cong (show t ∩ sᶜ = (s ∪ t) ∩ sᶜ by grind)
    (k:=(h.union k).inter h.compl), T.diff h _ subset_union_left, add_sub_cancel]


variable [Abel C]

theorem fix (h : MeasurableSet s) {x : El X} (hx : x ∈ (e h).range) : e h x = x := by
  obtain ⟨y,rfl⟩ := hx
  rw [← Mor.seq_apply, T.idem]

theorem monotone (h : MeasurableSet s) (k : MeasurableSet t) (l : s ⊆ t) :
    (e h).range ≤ (e k).range := by
  rintro _ ⟨y,rfl⟩
  exact ⟨e h y,by rw [← Mor.seq_apply,T.mono h k l]⟩

theorem range_inter (h : MeasurableSet s) (k : MeasurableSet t) :
    (e (h.inter k)).range = (e h).range ⊓ (e k).range := by
  refine le_antisymm (le_inf (T.monotone _ _ inter_subset_left)
    (T.monotone _ _ inter_subset_right)) ?_
  rintro x ⟨xs,xt⟩
  exact ⟨x,by rw [T.inter h k,Mor.seq_apply,T.fix k xt,T.fix h xs]⟩

theorem range_union (h : MeasurableSet s) (k : MeasurableSet t) :
    (e (h.union k)).range = (e h).range ⊔ (e k).range := by
  refine le_antisymm ?_ (sup_le (T.monotone _ _ subset_union_left)
    (T.monotone _ _ subset_union_right))
  rw [T.union h k]
  rintro _ ⟨x,rfl⟩
  exact ⟨_,⟨x,rfl⟩,_,⟨e h.compl x,rfl⟩,by rw [Mor.add_apply,Mor.seq_apply]⟩


variable [Measured C]

theorem add (h : MeasurableSet s) (k : MeasurableSet t) (d : Disjoint s t) :
    rk (e (h.union k)).range = rk (e h).range + rk (e k).range := by
  rw [← rk_sup_add_rk_inf,← T.range_inter,← T.range_union,
    T.cong d.inter_eq (k:=MeasurableSet.empty),T.empty,Mor.range_zero,Sb.rk_bot,add_zero]

theorem dist_rank (h : MeasurableSet s) (k : MeasurableSet t) (l : s ⊆ t) :
    dist (e h) (e k) = rk (e k).range - rk (e h).range := by
  have b := T.add (k.inter h.compl) h (disjoint_left.mpr fun _ h => h.2)
  rw [T.diff h k l,T.cong (show (t ∩ sᶜ) ∪ s = t by grind) (k:=k)] at b
  rw [b,dist_comm,Mor.dist_eq,add_sub_cancel_right]
  rfl

omit T in
private theorem pos (p : Sb X) : 0 ≤ rk p :=
  (Sb.rk_bot X).symm.trans_le (rk_mono bot_le)

omit T in
private theorem build
    (m : ∀ {s : Set M}, MeasurableSet s → ℝ≥0∞)
    (z : m MeasurableSet.empty = 0)
    (add : ∀ {s t} (h : MeasurableSet s) (k : MeasurableSet t), Disjoint s t →
      m (h.union k) = m h + m k)
    (cont : ∀ {s : ℕ → Set M} (h : ∀ i, MeasurableSet (s i)), Monotone s →
      Tendsto (fun i => m (h i)) atTop (𝓝 (m (MeasurableSet.iUnion h)))) :

    ∃ μ : Measure M, ∀ {s} (h : MeasurableSet s), μ s = m h := by
  refine ⟨Measure.ofMeasurable _ z ?_,fun h => Measure.ofMeasurable_apply _ h⟩
  intro f h d
  have cc {s t} (eq : s = t) {h : MeasurableSet s} {k : MeasurableSet t} : m h = m k := by
    subst t; rfl
  let a n := ⋃ i < n, f i
  have aa n : MeasurableSet (a n) := .iUnion fun _ => .iUnion fun _ => h _
  have mono : Monotone a := by
    intro n k l x hx
    obtain ⟨i,b⟩ := mem_iUnion.mp hx
    obtain ⟨lt,b⟩ := mem_iUnion.mp b
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨lt.trans_le l,b⟩⟩
  have eq : (⋃ i, f i) = ⋃ n, a n := by
    exact (iUnion_subset fun i => ((subset_iUnion₂ i (lt_add_one i)).trans
      (subset_iUnion a (i+1)))).antisymm
      (iUnion_subset fun n => iUnion_subset fun i => iUnion_subset fun _ => subset_iUnion _ i)
  rw [cc eq (k:=MeasurableSet.iUnion aa)]
  refine ((ENNReal.hasSum_iff_tendsto_nat _).mpr ((cont aa mono).congr (fun n => ?_))).tsum_eq.symm
  induction n with
  | zero =>
    rw [cc (show a 0 = ∅ by simp [a]) (k:=MeasurableSet.empty),z]
    simp
  | succ n ih =>
    have : a (n+1) = a n ∪ f n := by ext; simp only [a, mem_iUnion,mem_union,Nat.lt_succ_iff_lt_or_eq]; simp [or_and_right, exists_or]
    rw [cc this (k:=(aa n).union (h n)), add (aa n) (h n), ih, Finset.sum_range_succ]
    exact disjoint_iUnion_left.mpr fun i => disjoint_iUnion_left.mpr fun lt => d lt.ne


def Fine (e : ∀ {s : Set M}, MeasurableSet s → Mor X X) : Prop :=
  ∀ {s : ℕ → Set M} (h : ∀ i, MeasurableSet (s i)), Monotone s →
    Tendsto (fun i => e (h i)) atTop (𝓝 (e (MeasurableSet.iUnion h)))

theorem meter (fine : Fine e) : ∃ m : Meter (Sb X) M,
    ∀ {s} (h : MeasurableSet s), m.cell s = (e h).range := by
  have rank_zero (f : Mor X X) : rk f.range = dist f 0 := by rw [Mor.dist_eq,sub_zero]; rfl
  have cont : Continuous (fun f : Mor X X => ENNReal.ofReal (rk f.range)) := by
    simp_rw [rank_zero]
    exact ENNReal.continuous_ofReal.comp (continuous_id.dist continuous_const)
  obtain ⟨μ,hμ⟩ := build (fun h => ENNReal.ofReal (rk (e h).range))
    (by rw [T.empty,Mor.range_zero,Sb.rk_bot,ENNReal.ofReal_zero])
    (fun h k d => by rw [T.add h k d,ENNReal.ofReal_add (pos _) (pos _)])
    (fun h mono => (cont.tendsto _).comp (fine h mono))
  let c (s : Set M) := if h : MeasurableSet s then (e h).range else ⊥
  have hc {s} (h : MeasurableSet s) : c s = (e h).range := dite_eq_left h
  exact ⟨Meter.ofCell c μ
    (by rw [hc MeasurableSet.empty,T.empty,Mor.range_zero])
    (by rw [hc MeasurableSet.univ,T.univ,Mor.range_aid])
    (fun h k => by rw [hc (h.inter k), hc h, hc k, T.range_inter h k])

    (fun h k => by rw [hc (h.union k), hc h, hc k, T.range_union h k])
    (fun h => by rw [hμ h, hc h, Sb.rk_bot,sub_zero]),
    fun h => (Meter.cell_ofCell h).trans (hc h)⟩

theorem fine_of (m : Meter (Sb X) M)
    (eq : ∀ {s} (h : MeasurableSet s), m.cell s = (e h).range) :
    Fine e := by
  intro s h mono
  have μ {s} (h : MeasurableSet s) : (m.measure s).toReal = rk (e h).range := by
    rw [m.measure_apply h,eq h,Sb.rk_bot,sub_zero,ENNReal.toReal_ofReal (pos _)]
  have b := (ENNReal.tendsto_toReal (measure_ne_top m.measure _)).comp
    (tendsto_measure_iUnion_atTop mono)
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have d := b.const_sub (m.measure (⋃ i, s i)).toReal
  rw [sub_self] at d
  refine d.congr (fun i => ?_)
  simp only [Function.comp_apply, μ (MeasurableSet.iUnion h), μ (h i),
    T.dist_rank (h i) _ (subset_iUnion s i)]

end Table

variable [Abel C]

theorem id_unique (f g : Mor X X)
    (ig : g ≫ₐ g = g)
    (r : f.range = g.range)
    (c : (aid X - f).range = (aid X - g).range) :
    f = g := by
  apply Mor.ext
  intro x
  have hz : f x ∈ g.range := r ▸ (show f x ∈ f.range from ⟨_,rfl⟩)
  obtain ⟨y,eq⟩ := hz
  have fix : g (f x) = f x := by rw [← eq, ← Mor.seq_apply,ig]
  have hz : (aid X - f) x ∈ (aid X - g).range := by rw [← c]; exact ⟨_,rfl⟩
  obtain ⟨z,eq⟩ := hz
  have eq0 : g ((aid X - f) x) = 0 := by
    rw [← eq,← Mor.seq_apply,Mor.sub_seq,ig,Mor.aid_seq,sub_self,Mor.zero_apply]
  rw [Mor.sub_apply,Mor.map_sub,fix] at eq0
  exact (sub_eq_zero.mp eq0).symm.trans (by simp)

variable [Measured C]
variable (m : Meter (Sb X) M)

theorem of_meter : ∃ e : ∀ {s : Set M}, MeasurableSet s → Mor X X,
    Table e ∧ Table.Fine e ∧ ∀ {s} (h : MeasurableSet s),
    m.cell s = (e h).range ∧
    (e h).graph = bip.snd.pull (m.cell s) ⊓ (bip.fst - bip.snd).pull (m.cell sᶜ) := by

  have g {s} (h : MeasurableSet s) :
      (bip.snd.pull (m.cell s) ⊓ (bip.fst - bip.snd).pull (m.cell sᶜ)).IsGraph := by
    intro x
    simp only [Sb.mem_inf,Mor.mem_pull,bip.snd_pair,Mor.sub_apply,bip.fst_pair]
    have hx : x ∈ m.cell s ⊔ m.cell sᶜ := by
      rw [← m.cell_union h h.compl,union_compl_self,m.cell_univ]; trivial
    obtain ⟨y,hy,z,hz,rfl⟩ := hx
    refine ⟨y,⟨hy, by simpa using hz⟩,?_⟩
    rintro v ⟨hv,hw⟩
    have : v-y ∈ m.cell s ⊓ m.cell sᶜ :=
      ⟨Sb.sub_mem _ hv hy, (show z - (y+z-v) = v-y by abel) ▸ Sb.sub_mem _ hz hw⟩
    rw [← m.cell_inter h h.compl,inter_compl_self,m.cell_empty,Sb.mem_bot] at this
    exact sub_eq_zero.mp this
  let e {s} (h : MeasurableSet s) := (g h).mor
  have eq {s} (h : MeasurableSet s) (x y) :
      e h x = y ↔ y ∈ m.cell s ∧ x-y ∈ m.cell sᶜ := by
    have b : bip.pair x y ∈ (e h).graph ↔ e h x = y := by simp
    rw [← b,(g h).graph_mor]; simp
  have cells {s} (h : MeasurableSet s) : m.cell s = (e h).range := by
    ext x
    exact ⟨fun hx => ⟨x,(eq h ..).mpr ⟨hx,by simp⟩⟩,

      by rintro ⟨y,rfl⟩; exact ((eq h ..).mp rfl).1⟩
  suffices T : Table e from
    ⟨e,T,T.fine_of m cells,fun h => ⟨cells h,(g h).graph_mor⟩⟩
  constructor
  · exact Mor.ext fun x => (eq MeasurableSet.univ ..).mpr (by simp)
  · intro s h
    refine Mor.ext fun x => (eq h.compl ..).mpr ?_
    obtain ⟨a,b⟩ := (eq h x _).mp rfl
    simpa using And.intro b a
  · intro s t h k
    apply Mor.ext
    intro x
    obtain ⟨a,b⟩ := (eq k x _).mp rfl
    have split : m.cell t = m.cell (s ∩ t) ⊔ m.cell (sᶜ ∩ t) := by
      rw [← m.cell_union (h.inter k) (h.compl.inter k),show s ∩ t ∪ sᶜ ∩ t = t by rw [← union_inter_distrib_right,union_compl_self,univ_inter]]
    rw [split] at a
    obtain ⟨y,hy,z,hz,de⟩ := a
    have ys := hy
    rw [m.cell_inter h k] at ys
    rw [m.cell_inter h.compl k] at hz
    have ys' : e h (e k x) = y := (eq h ..).mpr
      ⟨ys.1,by simpa [← de] using hz.1⟩
    rw [Mor.seq_apply,ys']
    refine (eq (h.inter k) ..).mpr ⟨hy,?_⟩
    rw [compl_inter,m.cell_union h.compl k.compl]
    exact ⟨_,hz.1,_,b,by rw [← de]; abel⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Plate
