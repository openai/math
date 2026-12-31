module

public import OAI.NumberTheory.Langlands.LatticeModifications.RateSchedule
public import OAI.NumberTheory.Langlands.UFrame.Branch

/-!
# Fiberwise rate briefings

For passage through another epoch we need slightly more than global
`Quotients`: the col-wise ratios should have a common positive limit
*even on each fiber* (though that limit may vary across fibers).
This allows thermal rescaling through arbitrary microscopic subepochs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter
open scoped Topology
namespace Schedule

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
variable {I J K : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}

structure Briefing (s : I → Schedule c) (b : U.Branch V) (t : J → Schedule c)
    (F : Face) (p : ℝ) : Prop where
  pos : 0 < p
  ratios : ∃ l : I → ℝ, Tendsto l U.f (𝓝 p) ∧ ∀ᶠ i in U.f,
    ∀ a ∈ F, Tendsto (fun j => (s i).pixel a / (t j).pixel a) (b.over i).f (𝓝 (l i))

namespace Briefing

variable {s : I → Schedule c} {t : J → Schedule c} {b : U.Branch V} {p : ℝ} {F : Face}

lemma quotients (h : Briefing s b t F p) : Quotients s b.reindex t F (fun _ => p) where
  pos _ _ := h.pos
  lim a ha := by
    obtain ⟨l,hl,g⟩ := h.ratios
    apply tendsto_nhds.mpr
    intro d hd hm
    apply (b.assemble (P := fun i j => (s i).pixel a / (t j).pixel a ∈ d)).2
    exact (g.and (hl (hd.mem_nhds hm))).mono fun i ⟨hi,gi⟩ => hi a ha (hd.mem_nhds gi)

lemma sub (h : Briefing s b t F p) {G : Face} (le : G ⊆ F) : Briefing s b t G p :=
  ⟨h.pos, h.ratios.imp fun _ => And.imp_right fun e => e.mono fun _ hi a ha => hi a (le ha)⟩

private lemma pixel_pos (s : Schedule c) (a : Col) : 0 < s.pixel a :=
  s.ratio_pos ({(default : Badge) with col := a} : Badge)

lemma refl (s : I → Schedule c) (b : U.Branch V) (F : Face) :
    Briefing s b (fun j => s (b.base j)) F 1 :=
  ⟨by norm_num, _, tendsto_const_nhds, .of_forall fun i a _ =>
    tendsto_const_nhds.congr' ((b.back i).mono fun _ e => by
      beta_reduce
      rw [e, div_self (pixel_pos ..).ne'])⟩
/-- Take limits further along fibers; the inner limits tend to the
outer limit. -/
lemma trace {x : J → ℝ} {c : ℝ} (hx : Tendsto x V.f (𝓝 c)) (v : I → UFrame J)
    (e : ∀ (P : J → Prop), (∀ᶠ j in V.f, P j) → ∀ᶠ i in U.f, ∀ᶠ j in (v i).f, P j) :
    ∃ z : I → ℝ, Tendsto z U.f (𝓝 c) ∧ ∀ᶠ i in U.f, Tendsto x (v i).f (𝓝 (z i)) := by
  let z i := Classical.epsilon fun y => Tendsto x (v i).f (𝓝 y)
  have tz : ∀ᶠ i in U.f, Tendsto x (v i).f (𝓝 (z i)) := by
    have mem : Set.Icc (c-1) (c+1) ∈ 𝓝 c := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [e _ (hx.eventually mem)] with i hi
    obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds ((v i).ultra.map x)
      (le_principal_iff.mpr hi)
    exact Classical.epsilon_spec (p := fun y => Tendsto x (v i).f (𝓝 y)) ⟨y,hy⟩
  refine ⟨z, ?_, tz⟩
  intro s hs
  obtain ⟨d,m,cl,sub⟩ := exists_mem_nhds_isClosed_subset hs
  exact (tz.and (e _ (hx.eventually m))).mono fun _ ⟨a,b⟩ => sub (cl.mem_of_tendsto a b)

lemma trans {r : K → Schedule c} {d : V.Branch W} {q : ℝ}
    (h : Briefing s b t F p) (g : Briefing t d r F q) :
    Briefing s (b.trans d) r F (p * q) := by
  obtain ⟨x,hx,ex⟩ := h.ratios
  obtain ⟨y,hy,ey⟩ := g.ratios
  obtain ⟨z,hz,ez⟩ := trace hy b.over (fun _ => b.eventually_iff.mp)
  refine ⟨mul_pos h.pos g.pos, _, hx.mul hz, ?_⟩
  filter_upwards [ex, b.eventually_iff.mp ey, ez] with i hi ei hz' a ha
  apply tendsto_nhds.mpr
  intro D hD m
  change ∀ᶠ j in ((b.trans d).over i).f, (s i).pixel a / (r j).pixel a ∈ D
  rw [b.eventually_trans_iff]
  filter_upwards [ei, ((hi a ha).mul hz').eventually (hD.mem_nhds m)] with j hj mj
  have t := (hj a ha).const_mul ((s i).pixel a / (t j).pixel a)
  simp_rw [div_mul_div_cancel₀ (pixel_pos _ _).ne'] at t
  exact t.eventually (hD.mem_nhds mj)

lemma epoch (h : Briefing s b t F p) (E : U.Epoch) :
    ∃ z, Tendsto z U.f (𝓝 p) ∧ ∀ᶠ i in U.f,
      Briefing s (show (E.inn i).Branch (b.after (E.inn i)) from
        ⟨b.base,b.over,b.back,.rfl⟩) t F (z i) := by
  obtain ⟨x,hx,ex⟩ := h.ratios
  obtain ⟨z,hz,ez⟩ := trace hx E.inn (fun _ => E.eventually_iff.mp)
  refine ⟨z,hz,?_⟩
  filter_upwards [hz.eventually (lt_mem_nhds h.pos), ez,E.eventually_iff.mp ex]
  exact fun i a b c => ⟨a,x,b,c⟩

end Briefing
end Schedule
end OAI.NumberTheory.Langlands.LatticeModifications
