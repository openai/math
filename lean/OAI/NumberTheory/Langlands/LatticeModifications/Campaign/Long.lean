module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Sticker

/-!
# Taking a short secant a long way

Ordinary lantern. Given the limiting scalar witness (w), its suitably
stopped tape has a low value. Apply the sampled secant list and then
concavity of actual ball infima to get an arbitrarily deep pole on
the same trial. We did *not* have to unstop prelimit witnesses.

The passage remembers a converging deck adjustment into an individual
bill.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Set Filter Topology MulOpposite Sampling

private lemma secant {c d r j : ℝ} {f : ℝ → ℝ}
    (h : ConcaveOn ℝ (Ici c) f) (hcd : c < d)
    (low : f d - f c < j * (d-c)) (hr : 0 ≤ r) :
    f (d+r) ≤ f d + j*r := by
  rcases hr.eq_or_lt with rfl|h0
  · simp
  have hr' : d < d+r := by linarith
  have z := (h.slope_anti_adjacent self_mem_Ici (mem_Ici.mpr (hcd.trans hr').le)
    hcd hr').trans_lt ((div_lt_iff₀ (sub_pos.mpr hcd)).mpr low)
  rw [div_lt_iff₀ (sub_pos.mpr hr')] at z
  linarith

private lemma clip_ball {X : Type} {s : Set X} (hs : s.Nonempty) (b h : ℝ)
    {t : ℝ} (ht : 0 < t) (w tape : X → ℝ)
    (bw : BddBelow (w '' s)) (bt : BddBelow (tape '' s))
    (eq : ∀ x ∈ s, tape x = min b ((w x - h) / t)) :
    sInf (tape '' s) = min b ((sInf (w '' s) - h)/t) := by
  apply le_antisymm
  · refine le_min ?_ ((le_div_iff₀ ht).mpr (le_sub_iff_add_le.mpr ?_))
    · obtain ⟨x,hx⟩ := hs
      exact (csInf_le bt (mem_image_of_mem _ hx)).trans ((eq _ hx).le.trans (min_le_left ..))
    · refine le_csInf (hs.image _) ?_
      rintro _ ⟨x,hx,rfl⟩
      rw [← le_sub_iff_add_le, ← le_div_iff₀ ht]
      exact (csInf_le bt (mem_image_of_mem _ hx)).trans ((eq _ hx).le.trans (min_le_right ..))
  · refine le_csInf (hs.image _) ?_
    rintro _ ⟨x,hx,rfl⟩
    rw [eq x hx]; gcongr
    exact csInf_le bw (mem_image_of_mem _ hx)

variable {J D X F : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable {P : Plaques J D} {B : Booth P X} [SMul J X] [IsTopologicalGroup J]

theorem Dispatch.travel
    {I : Type*} {U : Ultrafilter I} {z : I → D} {a : P.Stone}
    {bounded : Set D → Prop} {ξ c d j : ℝ} {M : DispatchList X D F}
    (dis : Dispatch B bounded ξ c d j M) (follow : Following bounded U z a)
    {h g : Sticker P X} {w : X → ℝ} (hg : ∀ x, max (g a x) 0 ≤ w x)
    {t ν : ℝ} (ht : 0 < t) (adm : Admitted B a (h a) w t ξ ν)
    (hν : 0 ≤ ν) (len : Lengthy B a w c)
    {c₀ : ℝ} (hh : h.Regular B.ball c₀) (gg : g.Regular B.ball c₀)
    (balls : ∀ x, ∀ r ≥ c₀, (B.ball x r).Nonempty)
    (hc : c₀ ≤ c) (hcd : c < d)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ b, ∃ k : J, ∃ γ, Passage U z (M b) k γ ∧
      ∃ z₀ ∈ (M b).sel, h.atD z₀ (M b).x > max (g.atD z₀ (M b).x) 0 ∧
      ∃ y ∈ B.ball (k • (M b).x) (d+R), w y < h.atD z₀ (M b).x - ν + t*j*R := by
  obtain ⟨p,hp,tape_ok,y,hy⟩ := adm
  let tape x := min p ((w x - h a x)/t)
  have low : tape y + ξ < p := by
    rw [← lt_sub_iff_add_lt]
    exact (min_le_right ..).trans_lt (by rwa [div_lt_iff₀ ht, mul_comm])
  have tb : BddBelow (range tape) := by
    obtain ⟨K,hK⟩ := hh.bounded
    refine ⟨min p ((0-K)/t), ?_⟩
    rintro _ ⟨x,rfl⟩
    unfold tape
    gcongr
    · exact (le_max_right _ _).trans (hg _)
    · exact le_of_abs_le (hK _ _)
  have low_inf : (⨅ x, tape x) + ξ ≤ p :=
    le_trans (add_le_add_left (ciInf_le tb y) _) low.le
  obtain ⟨b,k,γ,pass,safe,d_lt,slope⟩ := dis.respond follow tape_ok low_inf ⟨y,low⟩
  refine ⟨b,k,γ,pass,?_⟩
  let x := k • (M b).x
  let f r := sInf (w '' B.ball x r)
  let v := h a x
  have below {s} : BddBelow (w '' s) :=
    ⟨0,by rintro _ ⟨x,_,rfl⟩; exact (le_max_right _ _).trans (hg _)⟩
  have clip (r) (hr : c₀ ≤ r) :
      sInf (tape '' B.ball x r) = min p ((f r - v)/t) := by
    refine clip_ball (balls x _ hr) p v ht w tape below (tb.mono (image_subset_range ..)) ?_
    intro y hy
    rw [show v = _ from (hh.plateau _ hr a x y hy).symm]
  change sInf (tape '' B.ball x d) < p at d_lt
  change sInf (tape '' B.ball x d) - sInf (tape '' B.ball x c) < _ at slope
  have hd := hc.trans hcd.le
  rw [clip _ hd] at d_lt
  rw [clip _ hd, clip _ hc] at slope
  have d' := (min_lt_iff.mp d_lt).resolve_left (lt_irrefl p)
  rw [min_eq_right d'.le] at slope
  rw [div_lt_iff₀ ht] at d'
  have sf : f d - f c < t*j*(d-c) := by
    have hh : (f d - v)/t - (f c - v)/t < _ :=
      lt_of_le_of_lt (sub_le_sub_left (min_le_right ..) _) slope
    rw [← sub_div, div_lt_iff₀ ht] at hh
    linarith
  have fd : f d < v - ν := by linarith
  have adv : max (g a x) 0 < v := by
    apply lt_of_le_of_lt _ (fd.trans_le (sub_le_self _ hν))
    refine le_csInf ((balls x _ hd).image _) ?_
    rintro _ ⟨y,hy,rfl⟩
    rw [← gg.plateau _ hd a x y hy]
    exact hg _
  let l := d+R
  have late : f l < v - ν + t*j*R :=
    (secant (len x safe) hcd sf hR).trans_lt (by linarith)
  have labelLim : Tendsto (fun i => P.diagram (op (γ i) • z i)) (↑U : Filter I) (𝓝 (op k • a)) := by
    simp only [Plaques.diagram_smul]
    exact (continuous_op.continuousAt.tendsto.comp pass.tends).smul follow.lim
  have cost {h' : Sticker P X} (good : h'.Regular B.ball c₀) :
      Tendsto (fun i => h'.atD (op (γ i) • z i) (M b).x) (↑U : Filter I) (𝓝 (h' a x)) := by
    rw [show h' a x = _ from (good.natural ..).symm]
    exact ((good.printed _).tendsto _).comp labelLim
  obtain ⟨i,h1,h2,h3⟩ := (pass.sel.and ((Tendsto.eventually_lt
    ((cost gg).max tendsto_const_nhds) (cost hh) adv).and
    (Tendsto.eventually_lt tendsto_const_nhds
      (((cost hh).sub_const ν).add_const (t*j*R)) late))).exists
  refine ⟨_,h1,h2,?_⟩
  have hl : c₀ ≤ l := hd.trans (le_add_of_nonneg_right hR)
  obtain ⟨_,⟨y,hy,rfl⟩,hh⟩ := (csInf_lt_iff below ((balls x _ hl).image _)).mp h3
  exact ⟨y,hy,hh⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
