module

public import OAI.NumberTheory.Langlands.RawTransfer
public import OAI.NumberTheory.Langlands.PortCalc
public import OAI.NumberTheory.Langlands.UFrame.RankedFamily
import OAI.NumberTheory.Langlands.LawObservations

/-! Componentwise externality transfers to ranked ultraproducts.
Approximate admissible ports by strict ports in each component,
on neighborhoods projected along chosen lifts of every test. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I}
    {C D : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, Measured (C i)]
    [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]
    [∀ i, Abel (D i)] [∀ i, Measured (D i)]
    [∀ i, Tensor (D i)] [∀ i, TensorMeasured (D i)]
    [Serre.Available.{0}] {α : Type}

local notation "A" => ULPlan.cat (U.ranked C)

section

variable (f : ∀ i, TFun (C i) (D i)) (hf : ∀ i, (f i).Scales 1)
local notation "F" => U.rankedFamilyT f hf

@[instance_reducible]
def Raw.image (q : Raw (U.ranked C) α) : Raw (U.ranked D) α where
  src := F q.src
  tgt := F q.tgt
  arr i a := (f i).map (q.arr i a)

theorem Raw.image_top (q : Raw (U.ranked C) α) :
    (q.image f hf).top = q.top.map (F).toAF :=
  congrArg (Fmt.mk _ _) (funext fun _ => (U.rankedFamily_map ..).symm)

end

variable [Fintype α]

theorem PortVal.ul_admissible (x : PortVal A α)
    (v : ∀ i, PortVal (C i) α)
    (hs : Tendsto (fun i => (v i).src) U.f (𝓝 x.src))
    (ht : Tendsto (fun i => (v i).tgt) U.f (𝓝 x.tgt))
    (hi : ∀ {p q}, Fmt.Iso p q → x.rk p = x.rk q)
    (hr : ∀ q : Raw (U.ranked C) α,
      Tendsto (fun i => (v i).rk (q.val i)) U.f (𝓝 (x.rk q.top)))
    (ha : ∀ i, (v i).Admissible) : x.Admissible := by
  classical
  choose r he using fun q : Fmt A α => Raw.exists_iso q
  let post i (y : PortVal (C i) α) : PortVal A α :=
    (y.1,y.2.1,fun q => y.2.2 ((r q).val i))
  have cont (i) : Continuous (post i) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk
      (continuous_pi fun _ => (continuous_apply _).comp continuous_snd.snd))
  have lim : Tendsto (fun i => post i (v i)) U.f (𝓝 x) :=
    hs.prodMk_nhds (ht.prodMk_nhds (tendsto_pi_nhds.mpr fun q => by
      change Tendsto _ _ (𝓝 (x.rk q))
      rw [hi (he q).some]
      exact hr (r q)))
  let val i (p : Fmt (C i) α) : PortVal A α :=
    post i (p.portVal (tensorBi _))
  have val_lim (p : Raw (U.ranked C) α) :
      Tendsto (fun i => val i (p.val i)) U.f (𝓝 (p.top.portVal (tensorBi _))) :=
    (U.ranked_transfers C p.src).prodMk_nhds ((U.ranked_transfers C p.tgt).prodMk_nhds
      (tendsto_pi_nhds.mpr fun q => by
        rw [(len A).respectsSplit.sq _ _ (Fmt.pair_iso (tensorBi A) (.refl p.top) (he q).some)]
        exact p.rk_pair (r q)))
  apply mem_closure_iff_nhds.mpr
  intro t ht
  let b := {y : PortVal A α | y.src < x.src+1 ∧ y.tgt < x.tgt+1}
  have hb : b ∈ 𝓝 x :=
    (continuous_fst.continuousAt.eventually (gt_mem_nhds (lt_add_one x.src))).and
      (continuous_snd.fst.continuousAt.eventually (gt_mem_nhds (lt_add_one x.tgt)))
  obtain ⟨s,hs,hc,hst⟩ := exists_mem_nhds_isClosed_subset (inter_mem hb ht)
  have each (i) : ∃ p : Fmt (C i) α, s ∈ 𝓝 (post i (v i)) → val i p ∈ s := by
    by_cases h : s ∈ 𝓝 (post i (v i))
    · obtain ⟨_,hm,⟨p,rfl⟩⟩ :=
        mem_closure_iff_nhds.mp (ha i) _ ((cont i).continuousAt h)
      exact ⟨p,fun _ => hm⟩
    · exact ⟨⟨0,0,fun _ => 0⟩,fun k => (h k).elim⟩
  choose p hp using each
  have ok : ∀ᶠ i in U.f, val i (p i) ∈ s :=
    (lim.eventually (eventually_eventually_nhds.mpr hs)).mono hp
  let q : Raw (U.ranked C) α := Raw.of_seq p
    ⟨x.src+1, ok.mono (fun i h => (hst h).1.1.le)⟩
    ⟨x.tgt+1, ok.mono (fun i h => (hst h).1.2.le)⟩
  exact ⟨q.top.portVal (tensorBi _), (hst (hc.mem_of_tendsto (val_lim q) ok)).2, q.top, rfl⟩

variable (U)

theorem _root_.OAI.NumberTheory.Langlands.UFrame.rankedFamily_external [PortCriterion]
    (f : ∀ i, TFun (C i) (D i)) (hf : ∀ i, (f i).Scales 1) (h : ∀ i, (f i).External) :
    (U.rankedFamilyT f hf).External := by
  let F := U.rankedFamilyT f hf
  rw [TFun.external_iff, realizable_iff_portVal]
  intro n p₀
  obtain ⟨p,⟨e⟩⟩ := Raw.exists_iso p₀
  rw [Fmt.portVal_iso e]
  let v i := (p.val i).portVal
    (((ActionA.regular (D i)).restrict (f i)).toBiAF)
  refine PortVal.ul_admissible _ v (U.ranked_transfers D p.src) (U.ranked_transfers D p.tgt) ?_ ?_ ?_
  · intro q r e
    exact (len _).respectsSplit.sq _ _ (Fmt.pair_iso ((ActionA.regular _).restrict F).toBiAF
       (.refl p.top) e)
  · intro q
    have lim := p.rk_pair (q.image f hf)
    rw [Raw.image_top] at lim
    exact lim
  · exact fun i => (realizable_iff_portVal _).mp ((TFun.external_iff _).mp (h i)) (p.val i)

end OAI.NumberTheory.Langlands.Law
