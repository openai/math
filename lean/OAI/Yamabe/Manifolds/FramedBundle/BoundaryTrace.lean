module
public import OAI.Yamabe.Manifolds.FramedBundle.TraceOperators
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.FramedBundle.SectionGluing
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.Bundle.SobolevFamilies
import OAI.Yamabe.Manifolds.FiniteProducts
public import OAI.Yamabe.Boundary.JetComposition
public import OAI.Yamabe.Manifolds.FramedBundle.NormalJets
public import OAI.Yamabe.Sobolev.Domain

namespace OAI

/-!
# Splitting Sobolev sections at a torus boundary

Restriction to the two pieces of a glued bundle preserves the normal jets.
A pair of sections extends to a global section precisely when these jets
match at the seam. This description of the range shows that the splitting
map is a closed embedding.
-/

namespace Yamabe.Manifolds.BundleGluing

open Boundary Boundary.Jet Sobolev Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {m i : ℕ} [HighOrder m]

/-! ## Restriction with bundle identification -/

section

sobModels X D
sobModels A D'
variable [CompactSpace X] [CompactSpace A]

private lemma exists_restriction {V : VectorBundle X E} {W : VectorBundle A E}
    (hV : V.Regular ⊤) (hW : W.Regular ⊤)
    {f : A → X} (hf : Smooth ⊤ f) (hd : ∀ a, Function.Bijective (diff f a))
    (hi : Function.Injective f)
    {e : A → E ≃L[ℝ] E} (he : (V.pull f).SmoothBundleMap W ⊤ e) :
    ∃ L : V.SobolevSections m →L[ℝ] W.SobolevSections m, Function.Surjective L ∧
      ∀ u : V.SobolevSections m, (L u).val = fun a => e a (u (f a)) := by
  have hV' := hV.pull hf
  let b (a : A) := (e a).toContinuousLinearMap
  have hb : ((V.pull f).hom W).SobolevSection m b := he.smoothSection.sob (hV'.hom hW)
  refine ⟨((V.pull f).mapSobolev W m b).comp (V.pullSobolev f m), ?_, fun u => ?_⟩
  · exact (Bundle.bijective_mapSobolev hV' hW hb (fun a => (e a).bijective)).2.comp
      (Bundle.surjective_pullSobolev hV hf hd hi)
  · funext a
    rw [ContinuousLinearMap.comp_apply, Bundle.mapSobolev_apply hV' hW hb, Bundle.pullSobolev_apply hV hf hd]
    rfl

end

local notation "T" => UnitAddTorus (Fin 3)

variable {X A B : Type}
  [TopologicalSpace X] [Space X] [Domain X] [CompactSpace X]
  [TopologicalSpace A] [Space A] [Domain A] [CompactSpace A]
  [TopologicalSpace B] [Space B] [Domain B] [CompactSpace B]
  {g : Glue A B X T} {P : VectorBundleGluing A B X T E}
  (hg : g.Regular) (hP : P.Compatible g)

section Split
include hg hP

private lemma exists_restrictions :
    (∃ L : P.whole.bundle.SobolevSections m →L[ℝ] P.left.bundle.SobolevSections m, Function.Surjective L ∧
      ∀ u, (L u).val = P.leftSection g u) ∧
    (∃ R : P.whole.bundle.SobolevSections m →L[ℝ] P.right.bundle.SobolevSections m, Function.Surjective R ∧
      ∀ u, (R u).val = P.rightSection g u) := by
  cases domain X
  cases domain A
  cases domain B
  have hl (a) : Function.Bijective (diff g.left a) := (hg.invertible_left a).bijective
  have hr (b) : Function.Bijective (diff g.right b) := (hg.invertible_right b).bijective
  exact ⟨exists_restriction hP.whole.regular_bundle hP.left.regular_bundle hg.smooth_left hl g.left_inj hP.regular_left_map,
    exists_restriction hP.whole.regular_bundle hP.right.regular_bundle hg.smooth_right hr g.right_inj hP.regular_right_map⟩

private lemma split_rule : P.splitSpec g m (P.splitSobolev g m) := by
  obtain ⟨⟨L,-,hL⟩,⟨R,-,hR⟩⟩ := exists_restrictions (m := m) hg hP
  exact P.splitSobolev_spec_of g m ⟨L.prod R, fun u => ⟨hL u,hR u⟩⟩

public theorem splitSobolev_fst (u : P.whole.bundle.SobolevSections m) :
    (P.splitSobolev g m u).1.val = P.leftSection g u :=
  (split_rule hg hP u).1

public theorem splitSobolev_snd (u : P.whole.bundle.SobolevSections m) :
    (P.splitSobolev g m u).2.val = P.rightSection g u :=
  (split_rule hg hP u).2

public theorem splitSobolev_injective :
    Function.Injective (P.splitSobolev g m) := by
  intro u v h
  apply HilbertSections.val_injective
  apply P.ext_sect g
  · rw [← splitSobolev_fst hg hP, ← splitSobolev_fst hg hP, h]
  · rw [← splitSobolev_snd hg hP, ← splitSobolev_snd hg hP, h]

end Split

section Germs

include hP

omit [FiniteDimensional ℝ E] [Domain X] [CompactSpace X] [Domain A] [CompactSpace A] [Domain B]
    [CompactSpace B] in
private lemma near_left (s : X → E) :
    P.left.inTubeFrame g.leftTube (P.leftSection g s) =ᶠ[nb g.leftTube.side] P.whole.inTubeFrame g.tube s := by
  filter_upwards [dom_mem_nb g.leftTube] with z hz
  exact hP.rep_leftSection s hz

omit [FiniteDimensional ℝ E] [Domain X] [CompactSpace X] [Domain A] [CompactSpace A] [Domain B]
    [CompactSpace B] in
private lemma near_right (s : X → E) :
    P.right.inTubeFrame g.rightTube (P.rightSection g s) =ᶠ[nb g.rightTube.side] P.whole.inTubeFrame g.tube s := by
  filter_upwards [dom_mem_nb g.rightTube] with z hz
  exact hP.rep_rightSection s hz

include hg

omit [Domain A] [CompactSpace A] [Domain B] [CompactSpace B] in
private lemma no_jump (u : P.whole.bundle.SobolevSections m) (s : Side) :
    Agrees m s (P.whole.inTubeFrame g.tube u) g.tube.side (P.whole.inTubeFrame g.tube u) := by
  have h := FramedBundle.regGerm hg.tube hP.whole u
  rw [g.tube_side] at h
  exact (h.match_side _ _ le_rfl).agrees

public theorem left_jetL_splitSobolev (hi : i < m) (u : P.whole.bundle.SobolevSections m) :
    P.left.normalJet g.leftTube m i (P.splitSobolev g m u).1 = P.whole.normalJet g.tube m i u := by
  apply Modes.coef_injective
  rw [FramedBundle.coef_normalJet hg.regular_leftTube hP.left hi, FramedBundle.coef_normalJet hg.tube hP.whole hi,
    splitSobolev_fst hg hP, coeff_congr (near_left hP u.val)]
  exact no_jump hg hP u _ i hi

public theorem right_jetL_splitSobolev (hi : i < m) (u : P.whole.bundle.SobolevSections m) :
    P.right.normalJet g.rightTube m i (P.splitSobolev g m u).2 = P.whole.normalJet g.tube m i u := by
  apply Modes.coef_injective
  rw [FramedBundle.coef_normalJet hg.regular_rightTube hP.right hi, FramedBundle.coef_normalJet hg.tube hP.whole hi,
    splitSobolev_snd hg hP, coeff_congr (near_right hP u.val)]
  exact no_jump hg hP u _ i hi

end Germs

/-! ## From matching to gluing -/

private lemma reg_both_of_match {f : TorusCylinder → E} (h : MatchingJets m m .neg f .pos f) :
    SobolevGerm m .both f := by
  obtain ⟨u, hu, hl, hr⟩ := h.glue
  have ht : times .both = times .neg ∪ times .pos := by
    ext x
    exact iff_of_true trivial (le_total x 0)
  refine hu.congr (eventually_nb.mpr ?_)
  rw [ht, nhdsWithin_union, eventually_sup]
  exact ⟨eventually_nb.mp hl, eventually_nb.mp hr⟩

private lemma sob_of_locally {V : VectorBundle X E} (hV : V.Regular ⊤) {s : X → E}
    (h : ∀ x, ∃ u : V.SobolevSections m, s =ᶠ[𝓝 x] u.val) :
    V.SobolevSection m s := by
  rw [Bundle.sob_iff hV]
  intro x
  obtain ⟨u, he⟩ := h x
  exact Bundle.MixedSection.congr ((Bundle.sob_iff hV).mp u.property x)
    ((continuousAt_snd (p := ((0:ℝ),x))).eventually he)

private lemma locally_seam {V : FramedVectorBundle X T E} {t : Tube X T}
    (ht : t.Regular) (hV : V.Compatible t) {s : X → E}
    (h : SobolevGerm m t.side (V.inTubeFrame t s)) (y : T) :
    ∃ u : V.bundle.SobolevSections m, s =ᶠ[𝓝 (t.centralSlice y)] u.val := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨L, hL⟩ := FramedBundle.exists_periodic_germ_extension (m := m) ht hV
  refine ⟨L a, ?_⟩
  have he := ha.trans (hL a).symm
  rw [Tube.centralSlice, ← ht.map_nhds (t.centralSlice_domain y)]
  apply eventually_map.mpr
  have hle : 𝓝[t.domain] ((0,y) : TorusCylinder) ≤ nb t.side :=
    (nhdsWithin_mono _ (dom_subset_slab t)).trans (nhdsWithin_le_nb _ _)
  exact (he.filter_mono hle).mono fun z hz => (V.inTubeFrame_eq_iff t).mp hz

include hg hP

private lemma sob_join {l : P.left.bundle.SobolevSections m} {r : P.right.bundle.SobolevSections m}
    (h : MatchingJets m m .neg (P.left.inTubeFrame g.leftTube l) .pos (P.right.inTubeFrame g.rightTube r))
    {s : X → E} (hl : P.leftSection g s = l.val) (hr : P.rightSection g s = r.val) :
    P.whole.bundle.SobolevSection m s := by
  obtain ⟨⟨L,hL,eL⟩,⟨R,hR,eR⟩⟩ := exists_restrictions (m := m) hg hP
  refine sob_of_locally hP.whole.regular_bundle (g.induction _ ?_ ?_ ?_)
  · intro a ha
    obtain ⟨u, hu⟩ := hL l
    have he : P.leftSection g s = P.leftSection g u := by rw [hl, ← eL, hu]
    refine ⟨u, ?_⟩
    filter_upwards [hg.nhds_left ha] with x hx
    obtain ⟨b,rfl⟩ := hx
    exact (P.leftSection_eq_iff g).mp (congrFun he b)
  · intro b hb
    obtain ⟨u, hu⟩ := hR r
    have he : P.rightSection g s = P.rightSection g u := by rw [hr, ← eR, hu]
    refine ⟨u, ?_⟩
    filter_upwards [hg.nhds_right hb] with x hx
    obtain ⟨b',rfl⟩ := hx
    exact (P.rightSection_eq_iff g).mp (congrFun he b')
  · intro y
    refine locally_seam hg.tube hP.whole ?_ y
    have el := near_left hP s
    have er := near_right hP s
    rw [hl, g.leftTube_side] at el
    rw [hr, g.rightTube_side] at er
    rw [g.tube_side]
    exact reg_both_of_match (h.congr el.symm er.symm)

private lemma range_of_match {v : P.left.bundle.SobolevSections m × P.right.bundle.SobolevSections m}
    (h : MatchingJets m m .neg (P.left.inTubeFrame g.leftTube v.1) .pos (P.right.inTubeFrame g.rightTube v.2)) :
    v ∈ (P.splitSobolev g m).range := by
  obtain ⟨s,hl,hr⟩ := hP.exists_sect (h.seam (lt_of_lt_of_le (by decide) (high_order m)))
  let u : P.whole.bundle.SobolevSections m := ⟨s, sob_join hg hP h hl hr⟩
  exact ⟨u, Prod.ext
    (HilbertSections.val_injective ((splitSobolev_fst hg hP u).trans hl))
    (HilbertSections.val_injective ((splitSobolev_snd hg hP u).trans hr))⟩

omit [Domain X] [CompactSpace X] in
private lemma match_iff {l : P.left.bundle.SobolevSections m} {r : P.right.bundle.SobolevSections m} :
    MatchingJets m m .neg (P.left.inTubeFrame g.leftTube l) .pos (P.right.inTubeFrame g.rightTube r) ↔
      ∀ i < m, P.left.normalJet g.leftTube m i l = P.right.normalJet g.rightTube m i r := by
  rw [← g.leftTube_side, ← g.rightTube_side]
  constructor
  · intro h i hi
    apply Modes.coef_injective
    rw [FramedBundle.coef_normalJet hg.regular_leftTube hP.left hi, FramedBundle.coef_normalJet hg.regular_rightTube hP.right hi]
    exact h.agrees i hi
  · intro h
    refine ⟨FramedBundle.regGerm hg.regular_leftTube hP.left l, FramedBundle.regGerm hg.regular_rightTube hP.right r, le_rfl,
      fun i hi => ?_⟩
    rw [← FramedBundle.coef_normalJet hg.regular_leftTube hP.left hi, ← FramedBundle.coef_normalJet hg.regular_rightTube hP.right hi, h i hi]

public theorem mem_range_splitSobolev_iff
    (v : P.left.bundle.SobolevSections m × P.right.bundle.SobolevSections m) :
    v ∈ (P.splitSobolev g m).range ↔
      ∀ i < m, P.left.normalJet g.leftTube m i v.1 = P.right.normalJet g.rightTube m i v.2 := by
  constructor
  · rintro ⟨u,rfl⟩ i hi
    exact (left_jetL_splitSobolev hg hP hi u).trans (right_jetL_splitSobolev hg hP hi u).symm
  · exact fun h => range_of_match hg hP ((match_iff hg hP).mpr h)

public theorem mem_range_splitSobolev_iff_match
    (v : P.left.bundle.SobolevSections m × P.right.bundle.SobolevSections m) :
    v ∈ (P.splitSobolev g m).range ↔
      MatchingJets m m .neg (P.left.inTubeFrame g.leftTube v.1) .pos (P.right.inTubeFrame g.rightTube v.2) := by
  rw [mem_range_splitSobolev_iff hg hP, match_iff hg hP]

public theorem isClosedEmbedding_splitSobolev :
    IsClosedEmbedding (P.splitSobolev g m) := by
  have he : range (P.splitSobolev g m) =
      ⋂ i, ⋂ (_ : i < m), {v | P.left.normalJet g.leftTube m i v.1 = P.right.normalJet g.rightTube m i v.2} := by
    ext v
    simp only [mem_iInter, mem_ofPred_eq]
    exact mem_range_splitSobolev_iff hg hP v
  have hc : IsClosed (range (P.splitSobolev g m)) := by
    rw [he]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
    exact isClosed_eq
      ((P.left.normalJet g.leftTube m i).continuous.comp continuous_fst)
      ((P.right.normalJet g.rightTube m i).continuous.comp continuous_snd)
  obtain ⟨_, ha⟩ := (P.splitSobolev g m).antilipschitz_of_injective_of_isClosed_range
    (splitSobolev_injective hg hP) hc
  exact ha.isClosedEmbedding (P.splitSobolev g m).uniformContinuous

end Yamabe.Manifolds.BundleGluing

end OAI
