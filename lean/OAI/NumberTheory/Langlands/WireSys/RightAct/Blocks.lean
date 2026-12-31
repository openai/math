module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.ProductLaw
public import OAI.NumberTheory.Langlands.WireSys.RightAct.Separation
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Escape in blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.RightAct

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {R S T : WireSys C} {G : Type} [Group G]
variable {a : S.RightAct G} {I J K : Type} {X : C}

open Filter Topology

/-- Smallest intersection cost. -/
def price (a : S.RightAct G) (s : Finset J) (p : J → S.pred X) : ℝ :=
  ⨅ z, rk (a.meet s p z)

theorem price_glb (a : S.RightAct G) (s : Finset J) (p : J → S.pred X) :
    IsGLB (Set.range fun z => rk (a.meet s p z)) (a.price s p) :=
  isGLB_ciInf ⟨0, Set.forall_mem_range.mpr fun _ => S.rk_nonneg _⟩

theorem price_le (a : S.RightAct G) (s : Finset J) (p : J → S.pred X) (z : J → G) :
    a.price s p ≤ rk (a.meet s p z) :=
  (a.price_glb s p).1 ⟨z, rfl⟩

variable {t : G → ℝ}

theorem Separates.bound (h : a.Separates t) (s : Finset J) (p : J → S.pred X) :
    ∀ ε > (0 : ℝ), ∃ r, ∀ z, Sep t s z r → rk (a.meet s p z) ≤ a.price s p + ε := by
  intro ε hε
  obtain ⟨r, hr⟩ := h s p ε hε
  exact ⟨r, fun z hz => sub_le_iff_le_add.mp ((a.price_glb s p).2
    (Set.forall_mem_range.mpr fun _ => sub_le_iff_le_add.mpr (hr z hz _)))⟩

theorem Separates.tendsto (h : a.Separates t) (s : Finset J) (p : J → S.pred X)
    {z : I → J → G} {l : Filter I}
    (hz : ∀ j k, j ≠ k → Tendsto (fun i => |t (z i j) - t (z i k)|) l atTop) :
    Tendsto (fun i => rk (a.meet s p (z i))) l (𝓝 (a.price s p)) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun i =>
    hb.trans_le (a.price_le ..), fun b hb => ?_⟩
  obtain ⟨r, hr⟩ := h.bound s p ((b - a.price s p) / 2) (by linarith)
  have he : ∀ᶠ i in l, Sep t s (z i) r :=
    (eventually_all_finset _).mpr fun j _ => (eventually_all_finset _).mpr fun k _ =>
      eventually_all.mpr fun h => (hz j k h).eventually (eventually_ge_atTop _)
  exact he.mono fun i hi => (hr _ hi).trans_lt (by linarith)

/-- A surjective clock. -/
structure Clock (t : G → ℝ) : Prop where
  time (g h : G) : t (g * h) = t g + t h
  onto : Function.Surjective t

theorem Clock.spread (hc : Clock t) (J : Type) [Finite J] (b r : ℝ) :
    ∃ z : J → G, (∀ j, t (z j) ≤ b) ∧ (∀ j k, j ≠ k → r ≤ |t (z j) - t (z k)|) := by
  obtain ⟨n,f⟩ := Finite.exists_equiv_fin J
  obtain ⟨e⟩ := f
  let d := max r 0
  have hd : 0 ≤ d := le_max_right _ _
  choose z hz using fun j => hc.onto (b - (e j).val * d)
  have h {j k} (h : e j < e k) : r ≤ t (z j) - t (z k) := by
    have hh : ((e j).val : ℝ) + 1 ≤ (e k).val := by exact_mod_cast (show (e j).val + 1 ≤ _ from h)
    rw [hz, hz]
    linarith [mul_le_mul_of_nonneg_right hh hd, show r ≤ d from le_max_left ..]
  refine ⟨z, fun j => ?_, fun j k hj => ?_⟩
  · rw [hz]; exact sub_le_self _ (by positivity)
  · rcases (e.injective.ne hj).lt_or_gt with hl|hl
    · exact (h hl).trans (le_abs_self _)
    · exact (h hl).trans (by rw [abs_sub_comm]; exact le_abs_self _)

theorem Clock.escapes (hc : Clock t) (J : Type) [Finite J] :
    ∃ z : ℕ → J → G, (∀ j, Tendsto (fun i => t (z i j)) atTop atBot) ∧
      (∀ j k, j ≠ k → Tendsto (fun i => |t (z i j) - t (z i k)|) atTop atTop) := by
  choose z hz he using fun i : ℕ => hc.spread J (-i) i
  exact ⟨z, fun j => tendsto_atBot_mono (fun i => hz i j)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
    fun j k h => tendsto_atTop_mono (fun i => he i j k h) tendsto_natCast_atTop_atTop⟩

theorem Clock.join (hc : Clock t) [Finite K] (s : Finset J) (f : J → K)
    (z : J → G) (r : ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = f j → r ≤ |t (z i) - t (z j)|) :
    ∃ u : K → G, Sep t s (fun j => z j * u (f j)) r := by
  obtain ⟨d, hd⟩ := (s.finite_toSet.image (fun i => |t (z i)|)).bddAbove
  obtain ⟨u, -, hu⟩ := hc.spread K 0 (r + d + d)
  refine ⟨u, fun i hi j hj hij => ?_⟩
  rw [hc.time, hc.time]
  by_cases e : f i = f j
  · simpa [e] using h i hi j hj hij e
  · have hi' : |t (z i)| ≤ d := hd ⟨i, hi, rfl⟩
    have hj' : |t (z j)| ≤ d := hd ⟨j, hj, rfl⟩
    rw [abs_le] at hi' hj'
    have := hu _ _ e
    rw [le_abs] at this ⊢
    rcases this with h' | h'
    · left; linarith
    · right; linarith

private theorem collect (s : Finset J) [DecidableEq K] (f : J → K)
    (g : K → S.Emb T) (q : J → S.pred X) :
    ((s.image f).inf fun k => g k ((s.filter (fun j => f j = k)).inf q)) =
      s.inf fun j => g (f j) (q j) := by
  simp only [RawPP.Hom.app_finset_inf]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (Finset.le_inf fun k _ =>
    Finset.le_inf fun j hj => ?_)
  · exact (Finset.inf_le (Finset.mem_image_of_mem f hj)).trans
      (Finset.inf_le (Finset.mem_filter.mpr ⟨hj, rfl⟩))
  · obtain ⟨hj', rfl⟩ := Finset.mem_filter.mp hj
    exact Finset.inf_le hj'

theorem ProductLaw.glb_blocks {g : K → S.Emb T} (hg : a.ProductLaw g)
    (s : Finset J) (p : J → S.pred X) (f : J → K) (z : J → G) :
    IsGLB (Set.range fun u : K → G => rk (a.meet s p (fun j => z j * u (f j))))
      (rk (s.inf fun j => g (f j) (a.act (z j) (p j)))) := by
  classical
  simpa only [meet, act_mul, Emb.comp_app, collect] using
    hg.glb (s.image f) (fun k => (s.filter (fun j => f j = k)).inf fun j => a.act (z j) (p j))

theorem Separates.blocks [Finite K] (h : a.Separates t) (hc : Clock t)
    {g : K → S.Emb T} (hg : a.ProductLaw g)
    (s : Finset J) (p : J → S.pred X) (f : J → K) {z : I → J → G} {l : Filter I}
    (hz : ∀ j k, f j = f k → j ≠ k →
      Tendsto (fun i => |t (z i j) - t (z i k)|) l atTop) :
    Tendsto (fun i => rk (s.inf fun j => g (f j) (a.act (z i j) (p j))))
      l (𝓝 (a.price s p)) := by
  have H := fun i => hg.glb_blocks s p f (z i)
  rw [tendsto_order]
  constructor
  · intro b hb
    exact Eventually.of_forall fun i => hb.trans_le ((H i).2
      (Set.forall_mem_range.mpr fun _ => a.price_le ..))
  · intro b hb
    obtain ⟨r, hr⟩ := h.bound s p ((b - a.price s p) / 2) (by linarith)
    have he : ∀ᶠ i in l, ∀ j ∈ s, ∀ k ∈ s, j ≠ k → f j = f k →
        r ≤ |t (z i j) - t (z i k)| :=
      (eventually_all_finset _).mpr fun j _ => (eventually_all_finset _).mpr fun k _ =>
        eventually_all.mpr fun h => eventually_all.mpr fun e =>
          (hz j k e h).eventually (eventually_ge_atTop _)
    filter_upwards [he] with i hi
    obtain ⟨u, hu⟩ := hc.join s f (z i) r hi
    exact (((H i).1 ⟨u,rfl⟩).trans (hr _ hu)).trans_lt (by linarith)

end OAI.NumberTheory.Langlands.WireSys.RightAct
