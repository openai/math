module

public import OAI.NumberTheory.Langlands.WireSys.Continuation
import OAI.NumberTheory.Langlands.WireSys.Stage
import OAI.NumberTheory.Langlands.WireSys.Lift
import OAI.NumberTheory.Langlands.WireSys.EffectiveProof
import OAI.NumberTheory.Langlands.Meter.IsTag.Tag
import OAI.MeasureTheory.Langlands.LocallyCompactPolish
import OAI.NumberTheory.Langlands.WireSys.AttainedSub

/-!
# Finishing the abstract continuation

The remaining task is to align optimizers after extension. Use tagging
by negative-time slots to reduce a target to scalar targets. The tags
of deck orbits are scalar by shift covariance, so admit synchronous
winners; piecewise combination yields aligned near-optimizers because
the slots are asymptotically free. This gives alignment of true winners
without measurability, integral degree formulas or displacement estimates.
-/

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands
open scoped Ac
open Meter _root_.MeasureTheory Filter Set _root_.Topology

universe v

attribute [local instance 90] polishSpace_of_lc

namespace Resolution

variable {C : Ac.{v}} [Tensor C] {M S T : WireSys C}
  {a : S.RightAct (Multiplicative ℝ)}
  {X Y : C} {f : S.Emb T}
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]
  (R : Resolution a f X G)

noncomputable def orbit (x : T.pred Y) (b g : G) : T.pred Y :=
  R.d.act (1,b⁻¹ * g) x

lemma orbit_cont (x : T.pred Y) (b : G) : Continuous (R.orbit x b) :=
  (R.cont x).comp (continuous_const.prodMk (continuous_const.mul continuous_id))

variable [T.Independent]


lemma orbit_base {x : T.pred Y} {b t w}
    (h : (R.slot t).IsTag (T.pair X Y) (R.orbit x b) w) : f.range.mem w := by
  apply R.invariants
  intro k
  have h' := h.emb (R.d.act (1,k))
  rw [R.deck_slot] at h'
  have hr : (R.slot t).Read ((R.slot t).shift k⁻¹) (· * k⁻¹) := read_map ..
  refine h.unique ((hr.isTag h').congr (.of_forall fun g ↦ ?_)) |>.symm
  change R.d.act (1,k) (R.d.act (1,_) x) = R.d.act (1,_) x
  rw [← R.d.act_mul_app,
    show ((1, b⁻¹ * (g * k⁻¹)) : TimeGroup G) * (1,k) = (1,b⁻¹ * g)
      from Prod.ext (one_mul _) (by simp [mul_assoc])]

variable [T.Attained]
  {P : M.Quoted} {j : T.Emb M} (z : TimeGroup G)
  (st : P.Stage a (j.comp f))

include st

omit [T.Independent] [T.Attained] in
lemma sync_base (x : S.pred Y) :
    P.Sync j (j.comp (R.d.act z)) z.1.toAdd (f x) := by
  intro t r hr
  obtain ⟨y,h,h'⟩ := st.sync x z.1.toAdd t r hr
  refine ⟨f y, h, ?_⟩
  rw [← Emb.comp_app, ← Emb.comp_app, Emb.comp_assoc, R.over]
  exact h'

variable [M.Independent] [M.Attained] [S.Independent] [S.Attained]
  (eff : EffectiveTheorem.{v})

include eff

lemma free_shift {D : Set G} (hD : MeasurableSet D) :
    P.Free atTop (fun n : ℕ ↦ (j.comp (R.d.act z)) ((R.slot (0-n)).cell D)) := by
  have he (t : ℝ) : (R.d.act z) ((R.slot (0-t)).cell D) =
      (R.slot (z.1.toAdd-t)).cell ((· * z.2⁻¹) ⁻¹' D) := by
    rw [← Emb.cell_label, R.act_slot, shift, cell_map _ hD]
    rw [add_comm, ← add_sub_assoc, add_zero]
  simp only [Emb.comp_app, he]
  exact R.free_slot eff st j rfl ..


lemma sync (x : T.pred Y) : P.Sync j (j.comp (R.d.act z)) z.1.toAdd x := by
  have hX := R.pos
  apply Quoted.sync_of_lcyl j.attainClosed_range (j.mass_eq X ▸ hX)
  apply Quoted.sync_of_aligns
  apply Quoted.aligns_of_approx
  intro δ hδ
  let ε := δ / T.mass X
  have hε : 0 < ε := div_pos hδ hX
  let m (n : ℕ) := R.slot (0-n)
  let k := j.comp (R.d.act z)
  let OK (y : G → T.pred Y) :=
    ∃ w : ℕ → T.pred (X ⊗ₒ Y), (∀ n, (m n).IsTag (T.pair X Y) y (w n)) ∧
      P.Aligns j k z.1.toAdd w
  have horb (b : G) : OK (R.orbit x b) := by
    have ht n := (m n).isTag_tag (T.pair X Y) (R.orbit_cont x b).aestronglyMeasurable
    refine ⟨_, ht, Quoted.aligns_of_sync (fun n ↦ ?_)⟩
    obtain ⟨_, hy⟩ := R.orbit_base (ht n)
    rw [← hy]
    exact R.sync_base z st _
  let c D n := ((m n).onLeft (T.pair X Y)).cell D
  have hc D (hD : MeasurableSet D) :
      P.Free atTop (fun n ↦ j (c D n)) ∧ P.Free atTop (fun n ↦ k (c D n)) := by
    have h (l : T.Emb M) (hf : P.Free atTop (fun n ↦ l ((m n).cell D))) :
        P.Free atTop (fun n ↦ l (c D n)) := by

      change P.Free _ (fun n ↦ l (T.ten.cyl Y ((m n).cell D)))
      simp only [Tariff.Free, Emb.app_cyl, Fees.cyl]
      simpa only [zero_mul] using (hf.tendsto 0).mul_const (M.mass Y)
    exact ⟨h _ (R.free_slot eff st j rfl 0 D), h _ (R.free_shift z st eff hD)⟩
  classical
  have hp {D} (hD : MeasurableSet D) {y y'} (hy : OK y) (hy' : OK y') :
      OK (D.piecewise y y') := by
    obtain ⟨w,ht,ha⟩ := hy
    obtain ⟨w',ht',ha'⟩ := hy'
    exact ⟨_, fun n ↦ (ht n).piecewise (ht' n) hD,
      ha.glue ha' (hc D hD) (hc _ hD.compl)
        (fun n ↦ (cell_isCompl _ hD).disjoint)
        (fun n ↦ (ht n).splits D hD)
        (fun n ↦ (ht' n).splits D hD)⟩
  let patch (K : Set G) :=
    ∃ D, MeasurableSet D ∧ K ⊆ D ∧ ∃ y, OK y ∧ ∀ g ∈ D, dist x (y g) ≤ ε
  have h : patch univ := by
    refine isCompact_univ.induction_on ?_ ?_ ?_ ?_
    · exact ⟨_,.empty,Subset.rfl,_,horb 1,fun _ h ↦ h.elim⟩
    · rintro _ _ hk ⟨D,hD,h,h'⟩
      exact ⟨D,hD,hk.trans h,h'⟩

    · rintro _ _ ⟨D,hD,h,y,hy,hd⟩ ⟨D',hD',h',y',hy',hd'⟩
      refine ⟨_, hD.union hD', union_subset_union h h', _, hp hD hy hy', fun g hg ↦ ?_⟩
      by_cases h : g ∈ D
      · simpa only [piecewise_eq_of_mem _ _ _ h] using hd g h
      · simpa only [piecewise_eq_of_notMem _ _ _ h] using hd' g (hg.resolve_left h)
    · intro g _
      let D := {b | dist x (R.orbit x g b) < ε}
      have hd : IsOpen D :=
        isOpen_lt (continuous_const.dist (R.orbit_cont x g)) continuous_const
      have hg : g ∈ D := by
        change dist x (R.d.act (1,g⁻¹ * g) x) < ε
        rwa [inv_mul_cancel, show ((1,1) : TimeGroup G) = 1 from rfl,
          R.d.act_one_app, dist_self]
      exact ⟨D, mem_nhdsWithin_of_mem_nhds (hd.mem_nhds hg),
        _, hd.measurableSet, Subset.rfl, _, horb g, fun _ hb ↦ le_of_lt hb⟩
  obtain ⟨D, -, h, y, ⟨w,ht,ha⟩, hd⟩ := h
  refine ⟨w, ha, .of_forall fun n ↦ ?_⟩
  have hx := (m n).isTag_const (T.pair X Y) x
  rw [dist_eq_rdist, show T.ten.lcyl X x = (T.pair X Y).right x from rfl, hx.rdist_eq (ht n)]
  refine (integral_mono (hx.integrable_rdist (ht n)) (integrable_const ε)
    (fun g ↦ by simpa only [dist_eq_rdist] using hd g (h trivial))).trans ?_
  rw [integral_const, measureReal_apply _ .univ, cell_univ, rk_top,
    show rk (⊥ : T.pred X) = 0 from T.len.bot, sub_zero, smul_eq_mul,
    mul_div_cancel₀ _ hX.ne']

end Resolution

public theorem continuation : Continuation.{v} := by
  intro C _ M S _ _ _ _ P a i st G _ _ _ _ _ X p hp
  obtain ⟨B, _, _, e, hs⟩ := st.realization p
  obtain ⟨T, _, _, f, R, hf, hu⟩ :=
    hp.resolve effectiveTheorem st.cont e
      (fun t ↦ by rw [Emb.comp_label]; exact hs _ (hp.toIsCocycle.emb _))
  have h : M.CanSplit X (i.label p) := by
    rw [f.label_injective (show f.label p = _ from
      Eq.trans hu (Eq.symm R.splits_zero))]
    exact R.canSplit effectiveTheorem st
  obtain ⟨v, hv⟩ := h
  obtain ⟨j,rfl,-⟩ := hp.extension f hu (hf.gen hu) i hv
  exact ⟨T, inferInstance, inferInstance, f, j, R, rfl, hu,
    fun z ↦ R.sync z st effectiveTheorem⟩

end OAI.NumberTheory.Langlands.WireSys
