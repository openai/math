module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLineSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamGeometry
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
public import OAI.NumberTheory.Transcendence.Lefschetz.AnalyticMoves
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Hypersurface
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamSlice
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCultivation
import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubbleLarge
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# Measuring arcs

We restrict the trial family to a suitable line, using the
captured-loop and leading-coefficient result (`BubbleTheorem`).
This gives the "recipe" for a measuring curve: a naive hypersurface
family on a measuring line, with data over the ordinary locus. This
file prepares that input; later we use resolution, extend to
the projective line, obtain a strict normal crossings family and
complete the construction.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Cultivation

open Cusp

variable {F : Farm}

/-- Recipe for a measuring curve. -/
public structure Recipe (G : TameFamily F) where
  L : LineGeometry ℚ
  ord : L.D.support.compl = L.ord.opensRange
  big : ∃ z : ℂ, z ≠ 0 ∧ aeval z L.d = 0
  x : F.X.X ⟶ PSpace (Fin (F.r+2))
  finite : IsFinite (prod.lift F.X.π x)
  surj : Surjective (prod.lift F.X.π x)
  first (z) : x z ∈ PSpace.chart 0 → z ∈ F.W
  H : (Space F.X).Raw
  reg : ((prod.fst ≫ x).lineMap (PSpace.O1 _ ^ (F.r+2))).Reg H
  center : (Cusp.zero F.X).rawMap H = x.rawMap (∏ i, PSpace.X i)
  Y : SchFT L.line.R
  slice : G.Slice Y
  eqn : (prod.lift slice.p Y.π).IsHypersurface ((prod.map (𝟙 _) L.ordAff).rawMap H)

public lemma lift_ordAff_pt {L : LineGeometry ℚ} (t : (Sp ℚ[X]).pt ℂ) (h : t.toRingHom L.d ≠ 0) :
    ∃ s, L.ordAff.pt s = t := by
  refine ⟨Sp.pt (IsLocalization.Away.lift _ (isUnit_iff_ne_zero.mpr h)), ?_⟩
  rw [L.ordAff_def, Sp.map_pt, Sp.toRingHom_pt]
  refine (congrArg Sp.pt ?_).trans (Sp.pt_toRingHom t)
  exact RingHom.ext (IsLocalization.Away.lift_eq _ (isUnit_iff_ne_zero.mpr h))

namespace Trial

open Scheme.Hom Scheme.pt

variable {σ : Type} {T : Scheme.{0}}

/-- Realizing the rational curve over a test scheme. -/
structure Match (b : Bubble σ) (l : T ⟶ Sp ℚ[X]) (u : T ⟶ P σ) : Prop where
  unit (z : T) : IsUnit (l.spCoord b.Q z)
  s (j : σ) : l.spCoord b.Q * u.rawMap (P.s j) = l.spCoord (b.P j)
  t : l.spCoord b.Q * u.rawMap (P.t σ) = l.spCoord b.R

variable {b : Bubble σ} {l : T ⟶ Sp ℚ[X]} {u : T ⟶ P σ}

lemma Match.comp (h : Match b l u) {S : Scheme.{0}} (a : S ⟶ T) :
    Match b (a ≫ l) (a ≫ u) where
  unit z := by rw [comp_spCoord,isUnit_rawMap]; exact h.unit _
  s j := by rw [comp_spCoord,comp_rawMap,RingHom.comp_apply,← map_mul,h.s,comp_spCoord]
  t := by rw [comp_spCoord,comp_rawMap,RingHom.comp_apply,← map_mul,h.t,comp_spCoord]

lemma exists_match [Finite σ] (hl : ∀ z, IsUnit (l.spCoord b.Q z)) :
    ∃ u, Match b l u := by
  let a := T.rinv (l.spCoord b.Q)
  have ha : l.spCoord b.Q * a = 1 := funext fun z ↦ Scheme.mul_rinv (hl z)
  have reg (p) : T.RegOn Set.univ (a * l.spCoord p) :=
    fun z _ ↦ ((l.regAt_spCoord _ z).rinv (hl z)).mul (l.regAt_spCoord _ z)
  obtain ⟨u,hs,ht⟩ := P.exists_map' (l ≫ Sp.map C) (fun j ↦ reg (b.P j)) (reg b.R)
  exact ⟨u, hl, by simp [hs, ← mul_assoc, ha], by rw [ht, ← mul_assoc, ha, one_mul]⟩

def cx (z : ℂ) : (Sp ℚ[X]).pt ℂ := Sp.pt (aeval z).toRingHom

lemma continuous_cx : Continuous cx := Sp.continuous_pt fun p ↦ p.continuous_aeval

lemma cx_val (z p) : (cx z).toRingHom p = aeval z p := by simp [cx]

lemma cx_unit (z p) : IsUnit (Sp.raw p (cx z).support) ↔ aeval z p ≠ 0 := by
  rw [← eval_ne_zero_iff, Sp.eval_raw, cx_val]

lemma Match.val (h : Match b l u) (x : T.pt ℂ) (z : ℂ) (e : l.pt x = cx z) :
    aeval z b.Q ≠ 0 ∧ P.coordinates σ (u.pt x) = b.val z := by
  have ev (p) : aeval z p = x.eval (l.spCoord p) := by
    rw [← cx_val, ← e, ← Sp.eval_raw, eval_pt]; rfl
  have ne : aeval z b.Q ≠ 0 := by rw [ev, eval_ne_zero_iff]; exact h.unit _
  refine ⟨ne, Prod.ext (funext fun j ↦ ?_) ?_⟩
  · rw [P.coordinates_s, eval_pt, Bubble.val]
    exact (eq_div_iff ne).mpr (by rw [mul_comm, ev, ← map_mul, h.s, ← ev])
  · rw [P.coordinates_t, eval_pt, Bubble.val]
    exact (eq_div_iff ne).mpr (by rw [mul_comm, ev, ← map_mul, h.t, ← ev])

variable [Fintype σ] (A : Trial F σ)

def Safe (u : T ⟶ P σ) : Prop := ∀ z, IsUnit (Sp.raw A.q (u z))

lemma locus (b : Bubble σ) :
    ∃ (T : Scheme.{0}) (l : T ⟶ Sp ℚ[X]) (u : T ⟶ P σ),
      IsOpenImmersion l ∧ Match b l u ∧ A.Safe u ∧
      ∀ z ∈ b.safe A.good, (cx z).support ∈ Set.range l := by
  let U := (Sp ℚ[X]).unitOpen (Sp.raw b.Q)
  have unit (z) : IsUnit (U.ι.spCoord b.Q z) :=
    (isUnit_rawMap U.ι _ z).mpr (Scheme.isUnit_of_mem_unitOpen z.property)
  obtain ⟨u,hu⟩ := exists_match unit
  let W := u ⁻¹ᵁ (P σ).unitOpen (Sp.raw A.q)
  refine ⟨_, W.ι ≫ U.ι, W.ι ≫ u, inferInstance, hu.comp _, ?_, fun z hz ↦ ?_⟩
  · exact fun z ↦ Scheme.isUnit_of_mem_unitOpen z.property
  · have mem : (cx z).support ∈ U :=
      (Sp.regAt_raw ..).mem_unitOpen.mpr ((cx_unit ..).mpr hz.1)
    obtain ⟨x,hx⟩ := (mem_range_pt_iff U.ι (cx z)).mpr ⟨⟨_,mem⟩,rfl⟩
    have hw : x.support ∈ W := by
      apply (Sp.regAt_raw ..).mem_unitOpen.mpr
      rw [← support_pt, ← A.mem_good, (hu.val x z hx).2]
      exact hz.2
    rw [← hx,support_pt]
    exact ⟨⟨_,hw⟩,rfl⟩

lemma mem_route (h : A.Safe u) (x : T.pt ℂ) : P.coordinates σ (u.pt x) ∈ A.good := by
  rw [A.mem_good,support_pt]
  exact h _

def route (h : A.Safe u) : C(T.pt ℂ, A.good) where
  toFun x := ⟨_,A.mem_route h x⟩
  continuous_toFun :=
    ((P.coordinates σ).continuous.comp u.continuous_pt).subtype_mk (A.mem_route h)

variable {n : ℕ} {x : A.good}

lemma captures {γ : Fin n → Curves.πpath x x} [IsOpenImmersion l]
    (h : A.Safe u) (m : Match b l u)
    (hl : ∀ z ∈ b.safe A.good, (cx z).support ∈ Set.range l)
    (hc : Captures (b.map A.good) γ) :
    Captures (A.route h) γ := by
  choose f hf using fun z : b.safe A.good ↦
    (mem_range_pt_iff ..).mpr (hl _ z.property)
  refine hc.of_factor _ ⟨f, ?_⟩ (fun z ↦ Subtype.ext (m.val _ _ (hf z)).2)
  apply l.isOpenEmbedding_pt.isEmbedding.continuous_iff.mpr
  exact (continuous_cx.comp continuous_subtype_val).congr (fun z ↦ (hf z).symm)

lemma exists_route [LineGeometry.Existence] (hz : b.Q.eval 0 = 0)
    {γ : Fin n → Curves.πpath x x} (hc : Captures (b.map A.good) γ) :
    ∃ (L : LineGeometry ℚ) (u : Sp L.line.R ⟶ P σ) (h : A.Safe u),
      L.D.support.compl = L.ord.opensRange ∧
      Match b L.ordAff u ∧ Captures (A.route h) γ := by
  obtain ⟨T,l,u,_,m,h,hl⟩ := A.locus b
  have ne : l.opensRange ≠ ⊥ := by
    obtain ⟨z,_⟩ := hc
    intro e
    exact ((SetLike.ext_iff.mp e) _).mp (hl _ z.property)
  have nz (y : Sp ℚ) : Sp.map (evalRingHom 0) y ∉ l.opensRange := by
    rintro ⟨z,e⟩
    have := m.unit z
    rw [spCoord_def, isUnit_rawMap, e, ← isUnit_rawMap, Sp.rawMap_map,
      coe_evalRingHom, hz, map_zero, Pi.zero_apply] at this
    exact not_isUnit_zero this
  obtain ⟨L, ord, e⟩ := LineGeometry.Existence.exists_for _ ne nz
  obtain ⟨a,ha⟩ : ∃ a, a ≫ l = L.ordAff :=
    ⟨_, IsOpenImmersion.lift_fac _ _ (show L.ordAff.opensRange ≤ l.opensRange from e.ge)⟩
  have ma := m.comp a
  rw [ha] at ma
  refine ⟨L, a ≫ u, fun z ↦ h (a z), ord,ma, A.captures _ ma ?_ hc⟩
  intro z hz
  change _ ∈ L.ordAff.opensRange
  rw [← e]
  exact hl z hz

omit [Fintype σ] in
lemma Match.bad {L : LineGeometry ℚ} {u : Sp L.line.R ⟶ P σ}
    (m : Match b L.ordAff u) (z : ℂ) (h : aeval z b.Q = 0) :
    aeval z L.d = 0 := by
  by_contra ne
  obtain ⟨s,hs⟩ := lift_ordAff_pt (L := L) (cx z) (by rwa [cx_val])
  exact (m.val s z hs).1 h

/-- Denominator-cleared equation on X × line. -/
def arc (b : Bubble σ) : (Space F.X).Raw :=
  let p := (prod.snd : Space F.X ⟶ _).spCoord
  A.toSeed.eqn prod.fst (p b.Q) (fun j ↦ p (b.P j)) (p b.R)

lemma reg_arc (b) :
    ((prod.fst ≫ A.x).lineMap (PSpace.O1 _ ^ (F.r+2))).Reg (A.arc b) := by
  rw [comp_lineMap]
  exact A.toSeed.reg_eqn _ (fun _ _ ↦ regAt_spCoord ..)
    (fun _ _ _ ↦ regAt_spCoord ..) (fun _ _ ↦ regAt_spCoord ..)

lemma center_arc (j : σ) (hq : b.Q.eval 0 = 0) (hr : b.R.eval 0 = 0)
    (hj : (b.P j).eval 0 = 1) (hk : ∀ k, k ≠ j → (b.P k).eval 0 = 0) :
    (Cusp.zero F.X).rawMap (A.arc b) = A.h j := by
  unfold arc
  simp only [Seed.rawMap_eqn, ← comp_spCoord, Cusp.zero,prod.lift_fst,prod.lift_snd,
    spCoord_comp_map, coe_evalRingHom, hq, hr]
  rw [Seed.eqn, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [hj]
  · intro k _ ne
    simp [hk k ne]

lemma arc_scale (m : Match b l u) :
    (prod.map (𝟙 _) l).rawMap (A.arc b) =
      (prod.snd ≫ l).spCoord b.Q *
        A.toSeed.equation prod.fst (prod.snd ≫ u) P.s (P.t σ) := by
  have hm := m.comp (prod.snd : (F.X.X ⨯ T) ⟶ _)
  simp only [arc, Seed.equation, Seed.rawMap_eqn, ← comp_spCoord, prod.map_fst,
    prod.map_snd,Category.comp_id, ← Seed.eqn_scale, mul_one, hm.s, hm.t]

lemma arc_pull (m : Match b l u)
    {Z : Scheme.{0}} {p : Z ⟶ A.S.X} {q : Z ⟶ T} (sq : IsPullback p q A.f u) :
    (prod.lift (p ≫ A.p) q).IsHypersurface
      ((prod.map (𝟙 _) l).rawMap (A.arc b)) := by
  rw [A.arc_scale m,mul_comm]
  have h := A.pull_eqn u sq
  refine ⟨h.closed, fun z ↦ ?_⟩
  rw [h.stalk, Pi.mul_apply, Ideal.span_singleton_mul_right_unit ((m.comp _).unit z)]

variable [Analytic.Connectivity] [Betti.AnalyticMoves]

def slice (h : A.Safe u) {Y : SFT T} {p : Y.X ⟶ A.S.X}
    (sq : IsPullback p Y.π A.f u) : A.family.Slice Y where
  g := A.route h
  map := p
  bij t := by
    have ht := sq.bijOn_pt t
    refine ⟨fun x hx ↦ ?_, fun _ hx _ hy e ↦ ht.2.1 hx hy (congrArg Subtype.val e), fun y hy ↦ ?_⟩
    · exact congrArg (P.coordinates σ) (ht.1 hx)
    · obtain ⟨x,hx,ex⟩ := @ht.2.2 y.val ((P.coordinates σ).injective hy)
      exact ⟨x,hx,Subtype.ext ex⟩
  closed := by
    have := (A.pull_eqn _ sq).closed
    simpa [prod.lift_fst,prod.lift_snd] using! (inferInstance :
      IsClosedImmersion (prod.lift (p ≫ A.p) Y.π ≫ (prod.braiding _ _).hom))
  snc := (A.pull_data sq h).1
  smooth := (A.pull_data sq h).1.smooth
  dim := (A.pull_data sq h).2

lemma exists_recipe (bub : BubbleTheorem) [LineGeometry.Existence]
    (γ : Fin n → Curves.πpath x x) :
    ∃ R : Recipe A.family, Captures R.slice.g γ := by
  classical
  obtain ⟨j,hj⟩ := A.simplex
  obtain ⟨b,hq,hp,hr,⟨z,hz,hbz⟩,hc⟩ :=
    bub.large A.open_good γ (fun k ↦ if k = j then 1 else 0) 0
  obtain ⟨L,u,h,ord,m,cap⟩ := A.exists_route hq hc
  have : IsSFT A.f := {}
  let Y : SchFT L.line.R := ⟨_,pullback.snd A.f u⟩
  have sq : IsPullback (pullback.fst A.f u) Y.π A.f u := .of_hasPullback ..
  have center := A.center_arc j hq hr (by simp [hp]) (fun _ ne ↦ by simp [hp,ne])
  exact ⟨{
    L := L
    ord := ord
    big := ⟨z,hz,m.bad z hbz⟩
    x := A.x
    finite := A.finite
    surj := A.surj
    first := A.first
    H := A.arc b
    reg := A.reg_arc b
    center := center.trans hj
    Y := Y
    slice := A.slice h sq
    eqn := A.arc_pull m sq }, cap⟩

end Trial

/-- For each farm, we can construct a tame family supporting recipes for
measuring curves that capture any prescribed finite tuple of loops. -/
public theorem farm_arc [Analytic.Connectivity] [Betti.AnalyticMoves]
    (bub : BubbleTheorem) [LineGeometry.Existence] (F : Farm) :
    ∃ G : TameFamily F,
      ∀ {x : G.good} {n : ℕ} (γ : Fin n → Curves.πpath x x),
        ∃ R : Recipe G, Captures R.slice.g γ := by
  obtain ⟨σ,_,⟨A⟩⟩ := Trial.exists_trial F
  exact ⟨A.family,fun γ ↦ A.exists_recipe bub γ⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Cultivation
