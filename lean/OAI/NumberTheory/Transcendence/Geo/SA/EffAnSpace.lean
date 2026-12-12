module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffAnCore
import OAI.NumberTheory.Transcendence.Geo.SA.EffPolynomial
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-! # Presentation of analytifications over probes

Effective affine atlas, compactifying stamp map, and quantification
chart by chart.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter

namespace OAI.NumberTheory.Transcendence.Effective.AnProcedure
open Geo

variable {R : Type} [CommRing R]

section

variable (P : AP R)

lemma coord_cont : Continuous (P.atPt : P.obj.X.pt ℂ → _) :=
  continuous_pi fun _ => Sp.continuous_toRingHom_apply _ _

open MvPolynomial in
lemma coords_closed :
    IsClosedEmbedding (fun y : P.obj.X.pt ℂ => (P.obj.π.pt y, P.atPt y)) := by
  have hc (p : MvPolynomial (Fin P.n) R) :
      Continuous (fun z : (Sp R).pt ℂ × (Fin P.n → ℂ) =>
        eval₂ z.1.toRingHom z.2 p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [eval₂_C]
      exact (Sp.continuous_toRingHom_apply _ _).comp continuous_fst
    | add _ _ hi hj =>
      simp only [eval₂_add]
      exact hi.add hj
    | mul_X _ _ hi =>
      simp only [eval₂_mul, eval₂_X]
      exact hi.mul ((continuous_apply _).comp continuous_snd)
  constructor
  · choose p hp using P.eqns.quot_surjective
    apply IsEmbedding.of_comp (P.obj.π.continuous_pt.prodMk (coord_cont P))
      (continuous_pi fun a => hc (p a))
    convert! Sp.isEmbedding_toRingHom P.eqns.Ring using 1
    funext y a
    have := P.eqns.map_quot (P.hom y) (p a)
    rw [hp, P.hom_base] at this
    exact this.symm
  · rw [show Set.range _ = {z : (Sp R).pt ℂ × (Fin P.n → ℂ) |
          P.eqns.Solves z.1.toRingHom z.2} from ?_]
    · unfold Eqns.Solves
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq (hc p) continuous_const
    · ext ⟨s,a⟩
      simp [← P.exists_pt_iff]
end

variable {X : SchFT R}

lemma graph_closed (c : AGChart X) :
    IsClosed (Set.range (fun y : c.P.obj.X.pt ℂ => (c.f.hom.pt y, c.P.atPt y))) := by
  have : X.X.IsSeparated := by
    constructor
    rw [← Limits.terminal.comp_from X.π]
    infer_instance
  apply IsProperMap.isClosed_range
  refine isProperMap_of_comp_of_t2 (c.f.hom.continuous_pt.prodMk (coord_cont c.P))
    ((X.π.continuous_pt.comp continuous_fst).prodMk continuous_snd) ?_
  simp only [Function.comp_def, ← Scheme.pt.pt_comp, c.f.over]
  exact (coords_closed c.P).isProperMap

lemma stamp_continuous (c : AGChart X) : Continuous (stamp c) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ Set.range c.f.hom.pt
  · obtain ⟨y,rfl⟩ := hx
    rw [ContinuousAt, ← c.f.hom.isOpenEmbedding_pt.map_nhds_eq, tendsto_map'_iff]
    change ContinuousAt (stamp c ∘ c.f.hom.pt) y
    rw [show stamp c ∘ c.f.hom.pt = Stamp.compress ∘ c.P.atPt from funext (stamp_apply c)]
    exact (Stamp.continuous.comp (coord_cont c.P)).continuousAt
  rw [ContinuousAt, outside _ _ hx, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u,v,hu,-,hx,hv,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) (isCompact_closedBall 0 ε⁻¹)
    (graph_closed c).isOpen_compl (by
      rintro z hz ⟨y,rfl⟩
      exact hx ⟨y,hz.1⟩)
  filter_upwards [hu.mem_nhds (hx rfl)] with x hx
  rw [dist_zero_right]
  by_cases t : x ∈ Set.range c.f.hom.pt
  · obtain ⟨y,rfl⟩ := t
    rw [stamp_apply, Stamp.norm_compress, inv_lt_comm₀ (by positivity) hε]
    apply lt_of_lt_of_le _ (le_max_right ..)
    apply lt_of_not_ge
    intro hle
    have : c.P.atPt y ∈ v := hv (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))
    exact h (Set.mk_mem_prod hx this) ⟨y,rfl⟩
  · rwa [outside _ _ t, norm_zero]

lemma stamp_detect (c : AGChart X) (y : c.P.obj.X.pt ℂ) (l : Filter (X.X.pt ℂ))
    (hb : Tendsto X.π.pt l (𝓝 (X.π.pt (c.f.hom.pt y))))
    (ht : Tendsto (stamp c) l (𝓝 (stamp c (c.f.hom.pt y)))) :
    l ≤ 𝓝 (c.f.hom.pt y) := by
  rw [stamp_apply] at ht
  rw [← Scheme.pt.pt_comp, c.f.over] at hb
  have h := hb.prodMk_nhds ((ht.fst_nhds.inv₀ (Stamp.fst_ne _)).smul ht.snd_nhds)
  rw [decode] at h
  intro s hs
  have hs' := c.f.hom.continuous_pt.continuousAt.preimage_mem_nhds hs
  rw [(coords_closed c.P).isEmbedding.nhds_eq_comap] at hs'
  obtain ⟨t,ht',hts⟩ := hs'
  refine ((ht.fst_nhds.eventually_ne (Stamp.fst_ne _)).and (h.eventually ht')).mono ?_
  rintro x ⟨hne,hxt⟩
  change (stamp c x).1 ≠ 0 at hne
  have : x ∈ Set.range c.f.hom.pt := by
    by_contra hx
    rw [outside _ _ hx] at hne
    exact hne rfl
  obtain ⟨z,rfl⟩ := this
  apply hts (a := z)
  simpa only [Set.mem_preimage, stamp_apply, decode, ← Scheme.pt.pt_comp, c.f.over] using! hxt

lemma atlas_embedding (d : AGAtlas X) :
    IsEmbedding (fun x : X.X.pt ℂ => (X.π.pt x, fun i => stamp (d.chart i) x)) := by
  let f := fun x : X.X.pt ℂ => (X.π.pt x, fun i => stamp (d.chart i) x)
  have hf : Continuous f :=
    X.π.continuous_pt.prodMk (continuous_pi fun _ => stamp_continuous _)
  constructor
  · apply isInducing_iff_nhds.mpr
    intro x
    refine le_antisymm (map_le_iff_le_comap.mp hf.continuousAt) ?_
    obtain ⟨i,y,rfl⟩ := d.cover_pt x
    have h := tendsto_comap (f := f) (x := 𝓝 (f ((d.chart i).f.hom.pt y)))
    exact stamp_detect (d.chart i) y _ h.fst_nhds (tendsto_pi_nhds.mp h.snd_nhds i)
  · intro x y he
    obtain ⟨i,z,rfl⟩ := d.cover_pt y
    simp only [Prod.mk.injEq, ← Scheme.pt.pt_comp, (d.chart i).f.over] at he
    exact inj_stamp _ _ _ he.1.symm ((congrFun he.2 i).trans (stamp_apply ..))

variable {T : Type}

def atlas (d : AGAtlas X) (s : T → (Sp R).pt ℂ) (y : AnProbe X s) :=
  (y.val.2, fun i => stamp (d.chart i) y.val.1)

lemma embedding_probe [TopologicalSpace T] (d : AGAtlas X) {s : T → (Sp R).pt ℂ}
    (hs : Continuous s) : IsEmbedding (atlas d s) := by
  have : Continuous (atlas d s) :=
    continuous_subtype_val.snd.prodMk (continuous_pi fun _ =>
      (stamp_continuous _).comp continuous_subtype_val.fst)
  apply IsEmbedding.of_comp this
    (((hs.comp continuous_fst).prodMk continuous_snd).prodMk continuous_fst)
  convert! ((atlas_embedding d).prodMap IsEmbedding.id).comp
    (IsEmbedding.subtypeVal (p := fun z : X.X.pt ℂ × T => X.π.pt z.1 = s z.2)) using 1
  funext y
  simp [atlas, ← y.property]
  rfl

lemma sa_atlas [SACoord T] (d : AGAtlas X) (s : T → (Sp R).pt ℂ) :
    SA ∅ (atlas d s) := by
  unfold atlas stamp
  sadef

/-! ## Parameterization from solutions of polynomial systems -/

section

variable (P : AP R) (s : T → (Sp R).pt ℂ)

def solves (z : T × (Fin P.n → ℂ)) : Prop := P.eqns.Solves (s z.1).toRingHom z.2

variable {P s}

lemma realizes (z : Subtype (solves P s)) :
    ∃ y, P.obj.π.pt y = s z.val.1 ∧ P.atPt y = z.val.2 := by
  simpa only [Sp.pt_toRingHom] using (P.exists_pt_iff _ _).mpr z.property

variable (P s)

def root (z : Subtype (solves P s)) := (realizes z).choose

variable {P s}

lemma root_π (z : Subtype (solves P s)) : P.obj.π.pt (root P s z) = s z.val.1 :=
  (realizes z).choose_spec.1

lemma root_coord (z : Subtype (solves P s)) : P.atPt (root P s z) = z.val.2 :=
  (realizes z).choose_spec.2

variable [IsNoetherianRing R] [SACoord T] (P) (hs : SA ∅ s)
include hs

omit [IsNoetherianRing R] in
lemma sa_solves : SA ∅ (solves P s) := by
  unfold solves Eqns.Solves
  classical
  simp only [← List.mem_toFinset]
  exact SA.forall_mem_finset fun p _ => (SA.mv_eval₂ _ (by sadef) (by sadef)).eq (by sadef)

lemma sa_root : SA ∅ (root P s) := by
  apply (SA.affine_iff (A := P.eqns.Ring)).mpr
  intro a
  obtain ⟨p,rfl⟩ := P.eqns.quot_surjective a
  refine (SA.mv_eval₂ p (e := fun z => (s z.val.1).toRingHom)
    (f := fun z => z.val.2) (by sadef) (by sadef)).congr fun z => ?_
  rw [← root_coord z, ← root_π z, ← P.hom_base]
  exact (P.eqns.map_quot _ p).symm
end

def convertPoint (c : AGChart X) (s : T → (Sp R).pt ℂ)
    (z : Subtype (solves c.P s)) : AnProbe X s :=
  ⟨(c.f.hom.pt (root _ _ z), z.val.1), by rw [← Scheme.pt.pt_comp, c.f.over, root_π]⟩

lemma cover (d : AGAtlas X) (s : T → (Sp R).pt ℂ) (x : AnProbe X s) :
    ∃ i, x ∈ Set.range (convertPoint (d.chart i) s) := by
  obtain ⟨i,y,hy⟩ := d.cover_pt x.val.1
  let c := d.chart i
  have hb : c.P.obj.π.pt y = s x.val.2 := by
    rw [← c.f.over, Scheme.pt.pt_comp, hy, x.property]
  let z : Subtype (solves c.P s) := ⟨(x.val.2,c.P.atPt y), by
    unfold solves; rw [← hb]; exact c.P.atPt_solves y⟩
  have r : root c.P s z = y := c.P.pt_ext ((root_π z).trans hb.symm) (root_coord z)
  exact ⟨i,z, Subtype.ext (Prod.ext ((congrArg _ r).trans hy) rfl)⟩

lemma object_probe [IsNoetherianRing R] [SACoord T] [SAObject ∅ T] [TopologicalSpace T]
    (d : AGAtlas X) {s : T → (Sp R).pt ℂ} (hs : SA ∅ s) (hc : Continuous s) :
    SAObject ∅ (AnProbe X s) := by
  have (P : AP R) := SAObject.subtype (sa_solves P hs)
  refine SAObject.of_cover (sa_atlas d s) (embedding_probe d hc).injective (fun i => ?_)
    (cover d s)
  have := sa_root (d.chart i).P hs
  unfold convertPoint
  sadef

/-! ## Effective procedure -/

variable [ESABase]

@[local effect] lemma solves_can :
    Can (ERING R, INPUT P : AP R, ECODE T, ALL s : T → (Sp R).pt ℂ,
      baseFamily s ⟶ₑ esa (solves P s)) := by
  unfold solves Eqns.Solves
  esa_eff

variable [AffineAPI] [AnCore]

@[local effect] lemma root_can :
    Can (ERING R, INPUT P : AP R, ECODE T, ALL s : T → (Sp R).pt ℂ,
      baseFamily s ⟶ₑ esa (root P s)) := by
  eff_intro' R P T s
  eff_apply AnCore.ofName
  · eff
  · eff
  · simp only [root_π]
    esa_eff
  · simp only [AP.names_iff, root_coord]
    esa_eff

variable [FullMapAPI]

@[local effect] lemma convert_can :
    Can (ERING R, ESCH R X, INPUT c : AGChart X, ECODE T, ALL s : T → (Sp R).pt ℂ,
      baseFamily s ⟶ₑ esa (convertPoint c s)) := by
  unfold convertPoint
  esa_eff

lemma quant_can :
    Can (ERING R, ESCH R X, INPUT _d : AGAtlas X, ECODE T, ALL s : T → (Sp R).pt ℂ,
      baseFamily s ⟶ₑ saQuant T ⟶ₑ saQuant (AnProbe X s)) := by
  eff_intro' R X d T s
  eff_unbox
  eff_intro' U p
  esa_via fun u => ∃ i z, p (u, convertPoint (d.chart i) s z)
  · esa_eff
  · ext u
    constructor
    · rintro ⟨i,z,h⟩; exact ⟨_,h⟩
    · rintro ⟨x,h⟩
      obtain ⟨i,z,rfl⟩ := cover d s x
      exact ⟨i,z,h⟩

attribute [local effect] stamp_can

public theorem assemblyStepSpace : AnSpace where
  probe := by
    eff_intro' R X T s
    eff_obtain d := can_element (AGAtlas X) inferInstance
    · eff
    have : SAObject ∅ T := by esa_sa
    have hs : SA ∅ s := by
      apply AnSA.sa_family
      all_goals eff_nested; eff
    have := object_probe d hs s.continuous
    eff_apply spaceData.of_embedding _ _ (atlas d s) (sa_atlas ..) (embedding_probe _ s.continuous)
    · eff_apply quant_can R X d <;> eff
    · eff
    · unfold atlas
      esa_eff

end OAI.NumberTheory.Transcendence.Effective.AnProcedure
