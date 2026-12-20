module

public import OAI.NumberTheory.RankCircuits.Spectrum.Arena
public import OAI.NumberTheory.RankCircuits.Cash

/-!
# Horizontal subdivision; stability
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


variable {F : Frame S} {U V : Set F.M}

/-- Abstract projection-gluing predicate. -/
def Glues (F : Frame S) (P : Set F.M → Prop) : Prop :=
  ∀ ⦃U x b⦄, IsCut U x b → P (U ∩ half x b) → P (U ∩ half (-x) (-b)) → P U

structure Mesh (F : Frame S) (i : Band) (T : Finset Band) (ε : ℝ) : Prop where
  tiny (j : Band) (h : j ∈ T) : i.a ≤ j.a ∧ j.b ≤ i.b ∧ j.b - j.a < ε
  use {P} (h : Glues F P) {U : Set F.M} (hU : IsCell U) (hs : U ⊆ F.slab i)
    (ok : ∀ j ∈ T, ∀ V, IsCell V → V ⊆ U → V ⊆ F.slab j → P V) : P U

lemma mesh (F : Frame S) (i : Band) {ε : ℝ} (he : 0 < ε) :
    ∃ T, Mesh F i T ε := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((i.b - i.a) / ε) (by norm_num : (1:ℝ) < 2)
  have h := (div_lt_iff₀ he).mp hn
  clear hn
  induction n generalizing i with
  | zero =>
    refine ⟨{i},?_,?_⟩
    · simpa using h
    intro P _ U hu hs a
    exact a i (by simp) U hu subset_rfl hs
  | succ n ih =>
    let m := (i.a + i.b)/2
    have mp : 0 < m := by cash [i.pos,i.lt]
    obtain ⟨t,ht⟩ := ih ⟨i.a,m,i.pos,by cash [i.lt]⟩ (by change m - i.a < _; cash)
    obtain ⟨s,hs⟩ := ih ⟨m,i.b,mp,by cash [i.lt]⟩ (by change i.b - m < _; cash)
    refine ⟨t ∪ s, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_union.mp hj with h|h
      · obtain ⟨a,b,c⟩ := ht.tiny j h
        exact ⟨a,b.trans (show m ≤ _ by cash [i.lt]),c⟩
      · obtain ⟨a,b,c⟩ := hs.tiny j h
        exact ⟨(show i.a ≤ m by cash [i.lt]).trans a,b,c⟩
    intro P g U hu hb a
    have cut : IsCut U F.H m := ⟨hu,F.H_ne_zero,fun _ => mp.ne'⟩
    refine g cut (ht.use g cut.left ?_ ?_) (hs.use g cut.flip.left ?_ ?_)
    · exact fun k hk => ⟨(hb hk.1).1,by simpa only [mem_half,F.inner_H] using hk.2⟩
    · exact fun _ h V g hv => a _ (Finset.mem_union_left _ h) V g (hv.trans inter_subset_left)
    · exact fun k hk =>
        ⟨by simpa only [mem_half,inner_neg_left, F.inner_H, neg_lt_neg_iff] using hk.2, (hb hk.1).2⟩
    · exact fun _ h V g hv => a _ (Finset.mem_union_right _ h) V g (hv.trans inter_subset_left)

/-- Bound on a projected element, on a slab. -/
lemma glue {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [Algebra L A]
    (act : Action S L A) (F : Frame S) (z : A) (m : ℝ) :
    Glues F (fun V => ‖act.e F V z‖ ≤ m) := by
  intro U x b c l r
  rw [← act.cut F c z]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le l r)

/-- Piecewise sufficient conditions to meet a constraint. -/
lemma via_mesh {α : Type} {N : Word S L α → ℝ} (R : Realizable.{1} N)
    {w : Word S L α} (h : IsCell U) {i} (hi : U ⊆ F.slab i) {g : ℝ → ℝ}
    {T δ} (m : Mesh F i T δ)
    (ok : ∀ j ∈ T, ∃ t, (∀ k ∈ U ∩ F.slab j, g k.fst ≤ t) ∧
      N (w.cut F (U ∩ F.slab j) (h.inter (F.slab_cell j))) ≤ exp (-t)) :
    Meets N w F U g := by
  obtain ⟨M,x,val⟩ := R
  intro V sub v b hb
  rw [← val, Model.Symbol.eval]
  refine m.use (glue M.act F (x.eval w) (exp (-b))) v (sub.trans hi) ?_
  intro j hj Z hZ zv zj
  obtain ⟨t,tg,g⟩ := ok j hj
  rcases Z.eq_empty_or_nonempty with e|⟨k,hk⟩
  · rw [e, M.act.empty, norm_zero]; exact Real.exp_nonneg _
  have zh : Z ⊆ U ∩ F.slab j := subset_inter (zv.trans sub) zj
  have bt := (hb k (zv hk)).trans (tg k (zh hk))
  rw [← val, Model.Symbol.eval] at g
  have a := M.contraction F hZ (M.act.e F (U ∩ F.slab j) (x.eval w))
  rw [M.act.inter F hZ (h.inter (F.slab_cell j)), inter_eq_left.mpr zh] at a
  exact a.trans (g.trans (Real.exp_le_exp.mpr (neg_le_neg bt)))

lemma stable (S : Scene) (L : Type) [NormedField L] : EnvelopeStable S L := by
  intro α N F U h g hg w hw ε he
  obtain ⟨i,hi⟩ := h.bounded
  obtain ⟨δ,hδ,mod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=i.a) (b:=i.b)).uniformContinuousOn_of_continuous hg.continuousOn) (ε/4) (by cash)
  obtain ⟨T,m⟩ := mesh F i hδ
  let c (j : Band) := w.cut F (U ∩ F.slab j) (h.cell.inter (F.slab_cell j))
  let t (j : Band) := g j.a - ε/2
  have osc (j) (hj : j ∈ T) (k : F.M) (hk : k ∈ U ∩ F.slab j) :
      |g k.fst - g j.a| < ε/4 := by
    obtain ⟨a,b,d⟩ := m.tiny j hj
    apply mod _ (Ioo_subset_Icc_self (hi hk.1)) _ ⟨a,j.lt.le.trans b⟩
    rw [Real.dist_eq]; cash [hk.2.1,hk.2.2]
  have : ∀ᶠ N' in 𝓝 N, ∀ j ∈ T, N' (c j) < exp (-(t j)) := by
    apply (eventually_all_finset T).mpr
    intro j hj
    apply (isOpen_lt (continuous_apply (c j)) continuous_const).eventually_mem
    exact (hw _ inter_subset_left _ (g j.a - ε/4) (fun k hk => by cash [osc j hj k hk])).trans_lt
      (Real.exp_lt_exp.mpr (by unfold t; cash))
  filter_upwards [this] with M hm hM
  exact via_mesh hM h.cell hi m fun j hj =>
    ⟨t j,fun k hk => by unfold t; cash [osc j hj k hk], (hm j hj).le⟩

lemma le_exp_slack {a b : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ exp (-(b-ε))) :
    a ≤ exp (-b) := by
  have t : Tendsto (fun ε => exp (-(b-ε))) (𝓝[>] 0) (𝓝 (exp (-b))) :=
    by simpa [ContinuousWithinAt] using ((show Continuous (fun ε => exp (-(b-ε))) by fun_prop).continuousWithinAt
      (s:=Ioi 0) (x:=0))
  exact ge_of_tendsto t (eventually_nhdsWithin_of_forall h)

lemma via_mesh_slab {α : Type} {N : Word S L α → ℝ} (R : Realizable.{1} N)
    {w : Word S L α} {g : ℝ → ℝ} {i T δ} (m : Mesh F i T δ)
    (ok : ∀ j ∈ T, ∃ t, (∀ r ∈ Ioo j.a j.b, g r ≤ t) ∧
      N (w.cut F (F.slab j) (F.slab_cell j)) ≤ exp (-t)) :
    Meets N w F (F.slab i) g := by
  apply via_mesh R (F.slab_cell i) subset_rfl m
  intro j hj
  obtain ⟨t,a,b⟩ := ok j hj
  refine ⟨t,fun k hk => a _ hk.2, ?_⟩
  have sub : F.slab j ⊆ F.slab i :=
    fun _ hk => Ioo_subset_Ioo (m.tiny j hj).1 (m.tiny j hj).2.1 hk
  simpa only [inter_eq_self_of_subset_right sub] using b

/-- Recover a full meets property from slabs. -/
lemma via_slabs {α : Type} {N : Word S L α → ℝ} (R : Realizable.{1} N)
    {w : Word S L α} {g : ℝ → ℝ} (hg : Continuous g)
    (i : Band) (h : Slabs N w F i.a i.b g) :
    Meets N w F (F.slab i) g := by
  intro V sub v b hb
  apply le_exp_slack
  intro ε he
  suffices h : Meets N w F (F.slab i) (fun r => g r - ε) from
    h V sub v _ fun k hk => sub_le_sub_right (hb k hk) _
  obtain ⟨δ,hδ,mod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=i.a) (b:=i.b)).uniformContinuousOn_of_continuous hg.continuousOn)
    (ε/2) (by cash)
  obtain ⟨T,m⟩ := mesh F i hδ
  apply via_mesh_slab R m
  intro j hj
  obtain ⟨a,b,d⟩ := m.tiny j hj
  have osc (r) (hr : r ∈ Ioo j.a j.b) : |g r - g j.a| < ε/2 := by
    apply mod _ (Ioo_subset_Icc_self (Ioo_subset_Ioo a b hr)) _ ⟨a,j.lt.le.trans b⟩
    rw [Real.dist_eq]; cash [hr.1,hr.2]
  exact ⟨g j.a - ε/2,fun r hr => by cash [osc r hr], h j a b _ fun r hr => by cash [osc r hr]⟩

omit [NormedField L] in
lemma to_slabs {α : Type} {N : Word S L α → ℝ}
    {w : Word S L α} {g : ℝ → ℝ} {i : Band} (h : Meets N w F (F.slab i) g) :
    Slabs N w F i.a i.b g :=
  fun _ a b t ht => h _ (fun _ hk => Ioo_subset_Ioo a b hk) _ t fun _ hk => ht _ hk

end OAI.NumberTheory.RankCircuits.Virtual
