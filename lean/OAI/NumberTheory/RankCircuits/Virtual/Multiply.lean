module

public import OAI.NumberTheory.RankCircuits.Virtual.Band

/-!
# Finishing the action laws
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open scoped Pointwise

section Separation
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U V : Set E}

lemma push_inner (hu : IsOpen U) {u : E} (h : u ≠ 0) (x : E) (hx : x ∈ U) :
    ∃ y ∈ U, ⟪u,x⟫ < ⟪u,y⟫ := by
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, x+t•u ∈ U :=
    (show Continuous fun t : ℝ => x+t•u by fun_prop).continuousWithinAt
      (hu.mem_nhds (by simpa))
  obtain ⟨t,he,ht⟩ := (e.and (eventually_mem_nhdsWithin)).exists
  exact ⟨_,he, by rw [inner_add_right,real_inner_smul_right]
                  exact lt_add_of_pos_right _ (mul_pos ht (real_inner_self_pos.mpr h))⟩

lemma split_threshold (hu : IsOpen U) (hv : IsOpen V) (nu : U.Nonempty) (nv : V.Nonempty)
    {u : E} (h : u ≠ 0) (b : ℝ) (g : U + V ⊆ half u b) :
    ∃ a : ℝ, U ⊆ half u a ∧ V ⊆ half u (b-a) := by
  have lt {x y} (hx : x ∈ U) (hy : y ∈ V) : ⟪u,x⟫ < b-⟪u,y⟫ :=
    lt_sub_iff_add_lt.mpr (by rw [← inner_add_right]; exact g (add_mem_add hx hy))
  let s := (fun x => ⟪u,x⟫) '' U
  have sn : s.Nonempty := nu.image _

  have ub {y} (hy : y ∈ V) : b-⟪u,y⟫ ∈ upperBounds s := by
    rintro _ ⟨x,hx,rfl⟩; exact (lt hx hy).le
  refine ⟨sSup s,fun x hx => ?_,fun y hy => ?_⟩
  · obtain ⟨w,hw,e⟩ := push_inner hu h x hx
    exact e.trans_le (le_csSup ⟨_,ub nv.some_mem⟩ ⟨_,hw,rfl⟩)
  · obtain ⟨w,hw,e⟩ := push_inner hv h y hy
    exact e.trans_le (le_sub_comm.mp (csSup_le sn (fun _ h => ub hw h)))

end Separation

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
  {z w : Sig S L α}

namespace World

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}

lemma band_mul (hU : IsCell U) (hV : IsCell V) {D} (h : U + V ⊆ D) {a b : W.A x}
    (ha : a ∈ W.band x F U) (hb : b ∈ W.band x F V) :
    a*b ∈ W.band x F D := by
  rcases U.eq_empty_or_nonempty with rfl|nu
  · rw [band_empty ha,zero_mul]; exact Submodule.zero_mem _
  rcases V.eq_empty_or_nonempty with rfl|nv
  · rw [band_empty hb,mul_zero]; exact Submodule.zero_mem _
  intro s hs
  have thresholds (f : ↥s) := split_threshold hU.isOpen hV.isOpen nu nv f.val.ne f.val.b
    (fun _ hk => hs (h hk) _ f.property)
  choose c hc hd using thresholds
  let s₁ := s.attach.image fun f => fence f.val (c f)
  let s₂ := s.attach.image fun f => fence f.val (f.val.b - c f)

  obtain ⟨z,hz,rfl,gz⟩ := ha s₁ (by
    intro k hk f hf
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf; exact hc g hk)
  obtain ⟨w,hw,rfl,gw⟩ := hb s₂ (by
    intro k hk f hf
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf; exact hd g hk)
  refine ⟨z*w,hz.mul hw,hz.val_mul hw,?_⟩
  intro f hf
  refine steep_mul (a := c ⟨f,hf⟩) (b := f.b - c ⟨f,hf⟩)
    (gz _ ?_) (gw _ ?_) (by cash)
  all_goals exact Finset.mem_image.mpr ⟨⟨f,hf⟩,by simp,rfl⟩

variable {G : Frame S}

lemma Steep.cross {g : Fence G} (h : W.Steep z x f)
    (he : F.site f.u = G.site g.u) (hb : f.b = g.b) : W.Steep z x g := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,h.weaken (Eventually.of_forall fun n => ⟨?_,?_⟩)⟩
  · change G.site (g.loc x n) = F.site (f.loc x n)
    rw [Fence.loc_site,Fence.loc_site,he]
  · change a-n*g.b ≤ a-n*f.b
    rw [hb]

lemma band_cross {D} (h : Tandem false F G U D) :
    W.band x F U ≤ W.band x G D := by
  suffices ∃ s t, Path U s ∧ Path D t ∧ ∀ z, W.Keeps z x s → W.Keeps z x t by
    obtain ⟨s,t,p,q,k⟩ := this
    intro a ha
    obtain ⟨z,hz,rfl,g⟩ := band_rep ha p
    exact (k z g).band q hz
  induction h with
  | univ => exact ⟨_,_,.start,.start,fun z _ => W.keeps_empty z x⟩
  | @cut _ _ _ u w b h g e _ ih =>
    obtain ⟨s,t,p,q,k⟩ := ih
    refine ⟨_,_,p.cut ⟨u,b,h.dir⟩ h,q.cut ⟨w,b,g.dir⟩ g,fun z hz => ?_⟩
    obtain ⟨sz,kz⟩ := keeps_insert.mp hz
    exact (k z kz).insert (sz.cross e rfl)

lemma band_one (h : 0 ∈ U) : (1 : W.A x) ∈ W.band x F U := by
  intro s hs
  refine ⟨1,W.eval_one x,W.val_one x,fun f hf => ?_⟩
  simpa using W.steep_scalar x 1 ((f.zero_mem.mp (hs h _ hf)).le)

lemma e_fixed (h : IsCell U) {a : W.A x} : W.e x F U a = a ↔ a ∈ W.band x F U :=
  ⟨fun ha => ha ▸ (W.grains x F).supported h a, (W.grains x F).fixes h⟩

def action (W : World S v α) (x) : Action S L (W.A x) where
  e := W.e x
  univ F := (W.grains x F).e_all
  empty F := (W.grains x F).e_empty
  cut F _ _ _ h := (W.grains x F).e_cut h
  inter F _ _ h g := (W.grains x F).e_inter h g
  one _ _ h g := (e_fixed h).mpr (band_one g)
  one_zero F _ h g := (W.grains x F).kills_away (fun _ => band_one) h g
  mul _ _ _ _ h g i j _ _ ha hb :=
    (e_fixed i).mpr (band_mul h g j ((e_fixed h).mp ha) ((e_fixed g).mp hb))
  cross h _ ha := (e_fixed h.symm.cell).mpr (band_cross h ((e_fixed h.cell).mp ha))

end World
end OAI.NumberTheory.RankCircuits.Virtual
