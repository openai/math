module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Snow
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.CleanBasic
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Pools with completed action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open CategoryTheory.Langlands
open Shadow Recovery Sample ArithmeticIntersections Arith
open Set Filter _root_.Topology
open scoped Ac Classical

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

variable {L : T.Level} {u v : B.pool.Word} {x y : B.model.R}

omit [SecondCountableTopology T.K] in
private def Along (L : T.Level) (u : B.pool.Word) (z : L.Z) (x y : B.model.R) : Prop :=
  ∃ f g, L.Drift z f g ∧ B.put u f = x ∧ B.put u g = y

omit [SecondCountableTopology T.K] in
private def roll (L : T.Level) (z : L.Z) (x : B.model.R) :=
  if h : ∃ y u, Along L u z x y then h.choose else x

section
variable [L.CoreScores] {z : L.Z}

private theorem Along.extend (sc : L.SnowScale) (h : Along L u z x y)
    (hu : u.rows ⊆ v.rows) : Along L v z x y := by
  obtain ⟨_,_,d,rfl,rfl⟩ := h
  obtain ⟨_,e,_,he,hp⟩ := L.frame_good.toSound.extend u v hu
  exact ⟨_,_,(Drift.clear (L.wires.clear_inv he)).seq ((sc d _).seq (.clear he)),
    (hp _).symm,(hp _).symm⟩

private theorem Along.roll_eq (sc : L.SnowScale) (h : Along L u z x y) :
    roll L z x = y := by
  have ex : ∃ y u, Along L u z x y := ⟨_,_,h⟩
  obtain ⟨v,hv⟩ : ∃ v, Along L v z x (roll L z x) := by
    rw [roll,dite_eq_left ex]
    exact ex.choose_spec
  obtain ⟨w,e⟩ := B.pool.exists_word (u.rows ∪ v.rows)
  obtain ⟨f,g,d,hx,hy⟩ := h.extend sc (v:=w) (by rw [e]; exact Finset.subset_union_left)
  obtain ⟨a,b,l,hx',hb⟩ := hv.extend sc (v:=w) (by rw [e]; exact Finset.subset_union_right)
  rw [← hb,← hy,← l.2,← d.2,L.put_inj w (hx.trans hx'.symm)]

private theorem Snow.roll_eq (sc : L.SnowScale) {f : Mor u.baseObj u.baseObj}
    (h : L.Snow f) (z : L.Z) :
    roll L z (B.put u f) = B.put u (L.arrowTr z f) :=
  Along.roll_eq sc ⟨_,_,h.drift z,rfl,rfl⟩

private theorem Drift.zero : L.Drift z (0 : Mor u.baseObj u.baseObj) 0 :=
  Drift.clear L.wires.score.clear_zero

private theorem Drift.neg {f g : Mor u.baseObj u.baseObj} (h : L.Drift z f g) :
    L.Drift z (-f) (-g) := by simpa using (Drift.zero (u:=u)).sub h

private theorem Drift.add {f f' g g' : Mor u.baseObj u.baseObj}
    (h : L.Drift z f g) (k : L.Drift z f' g') :
    L.Drift z (f+f') (g+g') := by simpa using h.sub k.neg

variable (L) in
private def shelf (w : Finset B.pool.I) : Subring B.model.R where
  carrier := {x | ∀ u : B.pool.Word, u.rows = w → ∃ f, L.Snow f ∧ B.put u f = x}
  zero_mem' u _ := ⟨_, (Drift.zero (z:= (1:L.Z))).1, L.put_zero u⟩
  one_mem' u _ := ⟨_, Snow.rat (L.wires.clear_aid _).rat,L.put_aid u⟩
  add_mem' hx hy u e := by
    obtain ⟨_,h,rfl⟩ := hx u e
    obtain ⟨_,k,rfl⟩ := hy u e
    exact ⟨_, ((h.drift 1).add (k.drift _)).1,L.put_add ..⟩
  neg_mem' hx u e := by
    obtain ⟨_,h,rfl⟩ := hx u e
    exact ⟨_, ((h.drift 1).neg).1,L.frame_good.neg ..⟩
  mul_mem' hx hy u e := by
    obtain ⟨_,h,rfl⟩ := hx u e
    obtain ⟨_,k,rfl⟩ := hy u e
    exact ⟨_, ((k.drift 1).seq (h.drift _)).1,L.put_seq ..⟩

private theorem Snow.on (sc : L.SnowScale) {f : Mor u.baseObj u.baseObj} (h : L.Snow f)
    {w} (hu : u.rows ⊆ w) : B.put u f ∈ shelf L w := by
  rintro v rfl
  obtain ⟨_,_,d,e,_⟩ := Along.extend sc ⟨_,_,h.drift 1,rfl,rfl⟩ hu
  exact ⟨_,d.1,e⟩

private theorem snow_iff_shelf (sc : L.SnowScale) (f : Mor u.baseObj u.baseObj) :
    B.put u f ∈ shelf L u.rows ↔ L.Snow f := by

  refine ⟨fun h => ?_,fun h => h.on sc le_rfl⟩
  obtain ⟨_,s,e⟩ := h u rfl
  rwa [← L.put_inj _ e]

variable [MetricSpace B.model.R] (de : ∀ x y, dist x y = L.score.rank (x-y))
include de

private theorem frozen_dist (f g : Mor u.baseObj u.baseObj) :
    dist (B.put u f) (B.put u g) = dist (track f) (track g) / (2 * L.wires.size u.baseObj) := by
  rw [de,← L.put_sub,(L.put_pres u).rank,L.track_metric,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),div_eq_mul_inv]

private theorem frozen_tendsto {I : Type} {l : Filter I} {f : I → Mor u.baseObj u.baseObj} {g}
    (h : Tendsto (fun n => track (f n)) l (𝓝 (track g))) :
    Tendsto (fun n => B.put u (f n)) l (𝓝 (B.put u g)) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  simpa only [frozen_dist de,zero_div] using h.div_const (2 * L.wires.size u.baseObj)

private theorem shelf_complete [ResolutionAPI false] [L.D.sub.sys.Complete] (sc : L.SnowScale)
    (w : Finset B.pool.I) : IsComplete (shelf L w : Set B.model.R) := by
  obtain ⟨u,rfl⟩ := B.pool.exists_word w
  refine completeSpace_coe_iff_isComplete.mp (Metric.complete_of_cauchySeq_tendsto ?_)
  intro x c
  choose f h e using fun n => (x n).property u rfl
  have cc : CauchySeq (fun n => track (f n)) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at c ⊢
    have ne : 2 * L.wires.size u.baseObj ≠ 0 :=
      mul_ne_zero (by norm_num) (inv_pos.mp (L.put_pres u).pos).ne'

    simpa only [Subtype.dist_eq, ← e, frozen_dist de, div_mul_cancel₀ _ ne, zero_mul] using
      c.mul_const (2 * L.wires.size u.baseObj)
  obtain ⟨g,hg,t⟩ := Snow.limit h cc
  refine ⟨⟨_,hg.on sc le_rfl⟩,?_⟩
  rw [tendsto_subtype_rng]
  simpa only [e] using frozen_tendsto de t

private theorem shelf_clean (sc : L.SnowScale)
    {M : T.Level} [M.CoreScores] {σ h} (clean : M.frame.Clean σ h) :
    Isometry h ∧ ∀ {w x}, x ∈ shelf L w → h x ∈ shelf L (w.image σ) := by
  have step (u v : B.pool.Word) (hv : u.rows.image σ = v.rows) :
      ∃ (Y : B.R.NG) (e : IsoA (u.baseObj ⊗ₒ Y) v.baseObj),
        L.wires.score.Clear e.hom ∧ ∀ f,
        h (B.put u f) = B.put v (e.inv ≫ₐ f ▷ₐ Y ≫ₐ e.hom) := by
    obtain ⟨_,_,_,c,k⟩ := clean u v (fun i hi => hv ▸ Finset.mem_image_of_mem _ hi)
    exact ⟨_,_,(L.clear_iff_integral _).mpr ((M.clear_iff_integral _).mp c),k⟩
  have sub (x y) : h (x-y) = h x - h y := by
    obtain ⟨u,f,g,rfl,rfl⟩ := L.put_pair_cover x y
    obtain ⟨v,hv⟩ := B.pool.exists_word (u.rows.image σ)
    obtain ⟨_,_,_,k⟩ := step u v hv.symm
    rw [← L.put_sub,k,k,k,sub_tMap,Mor.sub_seq,Mor.seq_sub,L.put_sub]
  refine ⟨Isometry.of_dist_eq (fun x y => ?_),?_⟩
  · rw [de,de,← sub,L.put_rank_agree M,(clean.pres M.frame_good).rank,mul_one]
  intro w x hx v hv
  obtain ⟨u,rfl⟩ := B.pool.exists_word w
  obtain ⟨f,hf,rfl⟩ := hx u rfl
  obtain ⟨_,_,c,k⟩ := step u v hv.symm

  exact ⟨_,((Drift.clear (L.wires.clear_inv c)).seq
    ((sc (hf.drift 1) _).seq (.clear c))).1,(k _).symm⟩

end

variable [ResolutionAPI false] [TowerCompletionAPI] [B.Valid] [T.Valid]
variable [MetricSpace B.model.R]

/-- Ice bank from the action on completed cuts. -/
theorem arctic [CoreScores (full (T:=T))]
    (lift : (full (T:=T)).LiftAction) (sc : (full (T:=T)).SnowScale)
    (L : T.Level) [L.CoreScores] (de : ∀ x y, dist x y = L.score.rank (x-y))
    {K : Type} [Group K] [TopologicalSpace K] (ρ : K →ₜ* T.K)
    (hk : range ρ = (L.kernel : Set T.K)) :
    ∃ ω : L.Sea K, L.Arctic ρ ω := by
  let F : T.Level := full
  have : F.D.sub.sys.Complete := T.complete.complete
  have df : ∀ x y, dist x y = F.score.rank (x-y) := by rw [← L.put_rank_agree F]; exact de
  let z (g) : F.Z := (1,ρ g)
  have kz g : ρ g ∈ L.kernel := show _ ∈ (_ : Set T.K) from hk ▸ mem_range_self g
  have lower (u : B.pool.Word) (f : Mor u.baseObj u.baseObj)
      (h : L.score.rat (B.put u f)) : F.Snow f ∧ ∀ g, F.arrowTr (z g) f = f := by
    obtain ⟨a,b⟩ := (snow_fixed lift L f).mp (Snow.rat ((L.put_pres u).rat_iff.mp h))
    exact ⟨a,fun g => b _ (kz g)⟩
  have supp {w x} (h : x ∈ shelf F w) : x ∈ B.model.onWord w := by
    obtain ⟨u,rfl⟩ := B.pool.exists_word w
    obtain ⟨_,_,rfl⟩ := h u rfl
    exact F.put_on ..

  let ω : L.Sea K := {
    ice := shelf F
    mono _ _ le _ h := by
      rename_i w _ _
      obtain ⟨u,rfl⟩ := B.pool.exists_word w
      obtain ⟨_,s,rfl⟩ := h u rfl
      exact s.on sc le
    supp := supp
    rat h m u e := by
      subst_vars
      obtain ⟨_,rfl⟩ := L.put_of u m
      exact ⟨_,(lower _ _ h).1,rfl⟩
    dist_eq := de
    complete := shelf_complete df sc
    row p {w _} h := by
      obtain ⟨u,rfl⟩ := B.pool.exists_word w
      obtain ⟨_,s,rfl⟩ := h u rfl
      rw [F.put_move, ← Pool.Word.rows_move]
      exact Snow.on (u:=u.move p) sc s le_rfl
    isometry p := (shelf_clean df sc (F.frame_good.toSound.clean_move p)).1
    independent d h k a b := by
      rw [← L.score.rank_pos,(L.score.tensorPair (supp h) (supp k) d).rank]
      exact mul_pos (L.score.rank_pos.mpr a) (L.score.rank_pos.mpr b)
    tr g := roll F (z g)
    tr_mem g {_ _} h u e := by
      obtain ⟨_,s,rfl⟩ := h u e
      exact ⟨_,(s.drift _).snow,(s.roll_eq sc _).symm⟩
    tr_rat g {x} h := by
      obtain ⟨u,f,rfl⟩ := F.put_cover x
      obtain ⟨s,k⟩ := lower _ _ h
      rw [s.roll_eq sc,k]
    tr_one {w _} h := by
      obtain ⟨u,e⟩ := B.pool.exists_word w
      obtain ⟨_,s,rfl⟩ := h u e
      rw [s.roll_eq sc,show z 1 = 1 by simp [z],s.tr_one lift]

    tr_mul g i {w _} h := by
      obtain ⟨u,e⟩ := B.pool.exists_word w
      obtain ⟨_,s,rfl⟩ := h u e
      rw [s.roll_eq sc,s.roll_eq sc,(s.drift _).snow.roll_eq sc,
        show z (g*i) = z g * z i by simp [z],s.tr_mul lift]
    tr_add g {w _ _} h k := by
      obtain ⟨u,e⟩ := B.pool.exists_word w
      obtain ⟨_,s,rfl⟩ := h u e
      obtain ⟨_,t,rfl⟩ := k u e
      rw [s.roll_eq sc,t.roll_eq sc]
      exact Along.roll_eq sc ⟨_,_,(s.drift _).add (t.drift _),F.put_add ..,F.put_add ..⟩
    tr_prod g {w _ _} h k := by
      obtain ⟨u,e⟩ := B.pool.exists_word w
      obtain ⟨_,s,rfl⟩ := h u e
      obtain ⟨_,t,rfl⟩ := k u e
      rw [s.roll_eq sc,t.roll_eq sc]
      exact Along.roll_eq sc ⟨_,_,(t.drift _).seq (s.drift _),F.put_seq ..,F.put_seq ..⟩
    tr_dist g {w _ _} h k := by
      obtain ⟨u,e⟩ := B.pool.exists_word w
      obtain ⟨_,s,rfl⟩ := h u e
      obtain ⟨_,t,rfl⟩ := k u e
      rw [s.roll_eq sc,t.roll_eq sc,frozen_dist df,frozen_dist df,s.track_dist lift t]
    tr_cont {w _} h := by
      obtain ⟨u,e⟩ := B.pool.exists_word w
      obtain ⟨_,s,rfl⟩ := h u e
      rw [funext (fun g => s.roll_eq sc (z g))]
      exact continuous_iff_continuousAt.mpr fun _ => frozen_tendsto df
        (((s.track_cont lift T.complete.continuous).comp
          (show Continuous z from continuous_const.prodMk ρ.continuous)).tendsto _)
    tr_row g p {w _} h := by
      obtain ⟨u,e⟩ := B.pool.exists_word w
      obtain ⟨_,s,rfl⟩ := h u e
      rw [s.roll_eq sc,F.put_move,F.put_move]
      exact Snow.roll_eq (u:=u.move p) sc s _
    clean hc := shelf_clean df sc hc
  }
  refine ⟨ω,fun _ _ => snow_iff_shelf sc _, ?_, ?_, ?_⟩
  · intro u f h fix
    have s := (snow_iff_shelf sc f).mp h
    refine (snow_fixed lift L f).mpr ⟨s, fun g hg => ?_⟩
    obtain ⟨k,rfl⟩ := hk.ge hg
    exact F.put_inj u ((s.roll_eq sc (z k)).symm.trans (fix k))
  · rintro _ _ h m u rfl
    obtain ⟨_,rfl⟩ := F.put_of u m
    exact ⟨_,Snow.rat ((F.put_pres u).rat_iff.mp h),rfl⟩
  · intro g x h
    obtain ⟨u,f,rfl⟩ := F.put_cover x
    have hf := (F.put_pres u).rat_iff.mp h
    exact ((Snow.rat hf).roll_eq sc (z g)).trans ((F.put_pres u).tr _ hf).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
