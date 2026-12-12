module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLineSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamGeometry
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
public import OAI.NumberTheory.Transcendence.Lefschetz.AnalyticMoves
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Hypersurface
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamSlice
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.TameFamilies
import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubbleLarge
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# Measuring arcs

Port `One/M/Fam/Arc`.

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

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Cultivation
variable {k₀ : Type} [Field k₀] {ζ : k₀ →+* ℂ}

open CuspBase
open MumfordTate.M hiding Farm

lemma closed_prod {X Y Z S : Scheme.{0}} [S.IsSeparated] {f : X ⟶ S} {g : Y ⟶ S}
    {a : Z ⟶ X} {b : Z ⟶ Y} {e : a ≫ f = b ≫ g}
    (h : IsClosedImmersion (pullback.lift a b e)) : IsClosedImmersion (prod.lift a b) := by
  let i := prod.lift (pullback.fst f g) (pullback.snd f g)
  have pb : IsPullback (pullback.fst f g ≫ f) i
      (prod.lift (𝟙 _) (𝟙 _)) (prod.map f g) := by
    refine .mk' (by ext <;> simp [i, pullback.condition]) ?_ ?_
    · intro _ _ _ _ t
      exact pullback.hom_ext
        (by simpa [i,prod.lift_fst] using t =≫ prod.fst)
        (by simpa [i,prod.lift_snd] using t =≫ prod.snd)
    · intro _ l r t
      have h₁ : l = (r ≫ prod.fst) ≫ f := by simpa [prod.lift_fst] using t =≫ prod.fst
      have h₂ : l = (r ≫ prod.snd) ≫ g := by simpa [prod.lift_snd] using t =≫ prod.snd
      exact ⟨pullback.lift _ _ (h₁.symm.trans h₂), by rw [pullback.lift_fst_assoc,h₁],
        by
          simp [i,prod.comp_lift,pullback.lift_fst,pullback.lift_snd]
          exact prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..)⟩
  have : IsClosedImmersion i := MorphismProperty.of_isPullback pb inferInstance
  simpa [i,prod.comp_lift,pullback.lift_fst,pullback.lift_snd] using
    (inferInstance : IsClosedImmersion (pullback.lift a b e ≫ i))

variable {F : Farm ζ}

/-- Recipe for a measuring curve. -/
public structure Recipe (G : Orchard F) where
  L : LineGeometry k₀
  ord : L.D.support.compl = L.ord.opensRange
  big : ∃ z : ℂ, z ≠ 0 ∧ L.d.eval₂ ζ z = 0
  x : F.X.X ⟶ PSpace (Fin (F.r+2))
  finite : IsFinite (prod.lift F.X.π x)
  surj : Surjective (prod.lift F.X.π x)
  first (z) : x z ∈ PSpace.chart 0 → z ∈ F.W
  H : (Space F.X).Raw
  reg : (((pullback.fst _ _) ≫ x).lineMap (PSpace.O1 _ ^ (F.r+2))).Reg H
  center : (CuspBase.zero F.X).rawMap H = x.rawMap (∏ i, PSpace.X i)
  Y : SchFT L.line.R
  slice : G.Slice (ordBase L) Y
  eqn : ∃ e : slice.p ≫ F.X.π = Y.π ≫ ordBase L,
    (pullback.lift slice.p Y.π e).IsHypersurface
      ((boxMap F.X.π (e := Sp.map C) L.ordAff rfl).rawMap H)

public lemma lift_ordAff_pt {L : LineGeometry k₀} (t : (Sp k₀[X]).pt ℂ) (h : t.toRingHom L.d ≠ 0) :
    ∃ s, L.ordAff.pt s = t := by
  refine ⟨Sp.pt (IsLocalization.Away.lift _ (isUnit_iff_ne_zero.mpr h)), ?_⟩
  rw [L.ordAff_def, Sp.map_pt, Sp.toRingHom_pt]
  refine (congrArg Sp.pt ?_).trans (Sp.pt_toRingHom t)
  exact RingHom.ext (IsLocalization.Away.lift_eq _ (isUnit_iff_ne_zero.mpr h))

variable [CharZero k₀]

namespace Trial

open Scheme.Hom Scheme.pt

variable {σ : Type} {T : Scheme.{0}}

def promote (k : Type) [Field k] [CharZero k] (p : ℚ[X]) : k[X] :=
  p.map (algebraMap ℚ k)

lemma eval_zero (p) :
    (promote k₀ p).eval 0 = algebraMap ℚ k₀ (p.eval 0) := by
  rw [promote,Polynomial.eval_map,eval₂_at_zero,coeff_zero_eq_eval_zero]

variable (ζ) in
lemma eval_promote (p) (z) :
    (promote k₀ p).eval₂ ζ z = aeval z p := by
  rw [promote, eval₂_map, Subsingleton.elim (ζ.comp _) (algebraMap ℚ ℂ)]
  rfl

/-- Realizing the rational curve over a test scheme. -/
structure Match (b : Bubble σ) (l : T ⟶ Sp k₀[X]) (u : T ⟶ P k₀ σ) : Prop where
  over : u ≫ P.π k₀ σ = l ≫ Sp.map C
  unit (z : T) : IsUnit (l.spCoord (promote k₀ b.Q) z)
  s (j : σ) : l.spCoord (promote k₀ b.Q) * u.rawMap (P.s j) = l.spCoord (promote k₀ (b.P j))
  t : l.spCoord (promote k₀ b.Q) * u.rawMap (P.t k₀ σ) = l.spCoord (promote k₀ b.R)

variable {b : Bubble σ} {l : T ⟶ Sp k₀[X]} {u : T ⟶ P k₀ σ}

lemma Match.comp (h : Match b l u) {S : Scheme.{0}} (a : S ⟶ T) :
    Match b (a ≫ l) (a ≫ u) where
  over := by rw [Category.assoc,h.over,Category.assoc]
  unit z := by rw [comp_spCoord,isUnit_rawMap]; exact h.unit _
  s j := by rw [comp_spCoord,comp_rawMap,RingHom.comp_apply,← map_mul,h.s,comp_spCoord]
  t := by rw [comp_spCoord,comp_rawMap,RingHom.comp_apply,← map_mul,h.t,comp_spCoord]

lemma exists_match [Finite σ] (hl : ∀ z, IsUnit (l.spCoord (promote k₀ b.Q) z)) :
    ∃ u, Match b l u := by
  let a := T.rinv (l.spCoord (promote k₀ b.Q))
  have ha : l.spCoord (promote k₀ b.Q) * a = 1 := funext fun z ↦ Scheme.mul_rinv (hl z)
  have reg (p) : T.RegOn Set.univ (a * l.spCoord p) :=
    fun z _ ↦ ((l.regAt_spCoord _ z).rinv (hl z)).mul (l.regAt_spCoord _ z)
  obtain ⟨u,ov,hs,ht⟩ := P.exists_map' (l ≫ Sp.map C) (fun j ↦ reg (promote k₀ (b.P j))) (reg (promote k₀ b.R))
  exact ⟨u, ov, hl, by simp [hs, ← mul_assoc, ha], by rw [ht, ← mul_assoc, ha, one_mul]⟩

variable (ζ) in
lemma cx_unit (z p) : IsUnit (Sp.raw (promote k₀ p) (point ζ z).support) ↔ aeval z p ≠ 0 := by
  rw [← eval_ne_zero_iff, Sp.eval_raw, point, Sp.toRingHom_pt, coe_eval₂RingHom, eval_promote]

omit [CharZero k₀] in
lemma base_pt (x : T.pt ℂ) (z : ℂ) (e : l.pt x = point ζ z) :
    (l ≫ Sp.map C).pt x = Sp.pt ζ := by
  rw [Scheme.pt.pt_comp,e,point,Sp.map_pt,Sp.toRingHom_pt]
  exact congrArg _ (RingHom.ext fun _ => eval₂_C ..)

lemma Match.val (h : Match b l u) (x : T.pt ℂ) (z : ℂ) (e : l.pt x = point ζ z) :
    aeval z b.Q ≠ 0 ∧ P.coord (u.pt x) = b.val z := by
  have ev (p) : aeval z p = x.eval (l.spCoord (promote k₀ p)) := by
    rw [spCoord_def,← eval_pt,e,Sp.eval_raw,point,Sp.toRingHom_pt,
      coe_eval₂RingHom, eval_promote]
  have ne : aeval z b.Q ≠ 0 := by rw [ev, eval_ne_zero_iff]; exact h.unit _
  refine ⟨ne, Prod.ext (funext fun j ↦ ?_) ?_⟩
  · rw [P.coord_s, eval_pt, Bubble.val]
    exact (eq_div_iff ne).mpr (by rw [mul_comm, ev, ← map_mul, h.s, ← ev])
  · rw [P.coord_t, eval_pt, Bubble.val]
    exact (eq_div_iff ne).mpr (by rw [mul_comm, ev, ← map_mul, h.t, ← ev])

variable [Fintype σ] (A : Trial F σ)

def Safe (u : T ⟶ P k₀ σ) : Prop := ∀ z, IsUnit (Sp.raw A.q (u z))

lemma locus (b : Bubble σ) :
    ∃ (T : Scheme.{0}) (l : T ⟶ Sp k₀[X]) (u : T ⟶ P k₀ σ),
      IsOpenImmersion l ∧ Match b l u ∧ A.Safe u ∧
      ∀ z ∈ b.safe A.good, (point ζ z).support ∈ Set.range l := by
  let U := (Sp k₀[X]).unitOpen (Sp.raw (promote k₀ b.Q))
  have unit (z) : IsUnit (U.ι.spCoord (promote k₀ b.Q) z) :=
    (isUnit_rawMap U.ι _ z).mpr (Scheme.isUnit_of_mem_unitOpen z.property)
  obtain ⟨u,hu⟩ := exists_match unit
  let W := u ⁻¹ᵁ (P k₀ σ).unitOpen (Sp.raw A.q)
  refine ⟨_, W.ι ≫ U.ι, W.ι ≫ u, inferInstance, hu.comp _, ?_, fun z hz ↦ ?_⟩
  · exact fun z ↦ Scheme.isUnit_of_mem_unitOpen z.property
  · have mem : (point ζ z).support ∈ U :=
      (Sp.regAt_raw ..).mem_unitOpen.mpr ((cx_unit ..).mpr hz.1)
    obtain ⟨x,hx⟩ := (mem_range_pt_iff U.ι (point ζ z)).mpr ⟨⟨_,mem⟩,rfl⟩
    have hw : x.support ∈ W := by
      apply (Sp.regAt_raw ..).mem_unitOpen.mpr
      rw [← support_pt, ← A.mem_good _
        (by rw [← Scheme.pt.pt_comp,hu.over]; exact base_pt _ _ hx),
        (hu.val x z hx).2]
      exact hz.2
    rw [← hx,support_pt]
    exact ⟨⟨_,hw⟩,rfl⟩

variable {d : T ⟶ Sp k₀}

omit [CharZero k₀] in
lemma route_mem (h : A.Safe u) (ov : u ≫ P.π k₀ σ = d) (x : d.An (Sp.pt ζ)) :
    P.coord (u.pt x.val) ∈ A.good := by
  rw [A.mem_good _ (by rw [← Scheme.pt.pt_comp,ov,x.property]),support_pt]
  exact h _

def route (h : A.Safe u) (ov : u ≫ P.π k₀ σ = d) :
    C(d.An (Sp.pt ζ), A.good) where
  toFun x := ⟨P.coord (u.pt x.val), A.route_mem h ov x⟩
  continuous_toFun :=
    (P.coord.continuous.comp (u.continuous_pt.comp continuous_subtype_val)).subtype_mk _

variable {n : ℕ} {x : A.good}

lemma captures {γ : Fin n → Curves.πpath x x} [IsOpenImmersion l]
    (h : A.Safe u) (m : Match b l u)
    (hl : ∀ z ∈ b.safe A.good, (point ζ z).support ∈ Set.range l)
    (hc : Captures (b.map A.good) γ) :
    Captures (A.route h m.over) γ := by
  choose f hf using fun z : b.safe A.good ↦
    (mem_range_pt_iff ..).mpr (hl _ z.property)
  refine hc.of_factor _ ⟨fun z => ⟨f z,base_pt _ _ (hf z)⟩, Continuous.subtype_mk ?_ _⟩
    (fun z ↦ Subtype.ext (m.val _ _ (hf z)).2)
  apply l.isOpenEmbedding_pt.isEmbedding.continuous_iff.mpr
  exact ((continuous_point ζ).comp continuous_subtype_val).congr (fun z ↦ (hf z).symm)

lemma exists_route [LineGeometry.Existence] (hz : b.Q.eval 0 = 0)
    {γ : Fin n → Curves.πpath x x} (hc : Captures (b.map A.good) γ) :
    ∃ (L : LineGeometry k₀) (u : Sp L.line.R ⟶ P k₀ σ) (h : A.Safe u),
      L.D.support.compl = L.ord.opensRange ∧
      ∃ m : Match b L.ordAff u, Captures (A.route h m.over) γ := by
  obtain ⟨T,l,u,_,m,h,hl⟩ := A.locus b
  have ne : l.opensRange ≠ ⊥ := by
    obtain ⟨z,_⟩ := hc
    intro e
    exact ((SetLike.ext_iff.mp e) _).mp (hl _ z.property)
  have nz (y : Sp k₀) : Sp.map (evalRingHom 0) y ∉ l.opensRange := by
    rintro ⟨z,e⟩
    have := m.unit z
    rw [spCoord_def, isUnit_rawMap, e, ← isUnit_rawMap, Sp.rawMap_map,
      coe_evalRingHom, eval_zero, hz, map_zero, map_zero, Pi.zero_apply] at this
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
lemma Match.bad {L : LineGeometry k₀} {u : Sp L.line.R ⟶ P k₀ σ}
    (m : Match b L.ordAff u) (z : ℂ) (h : aeval z b.Q = 0) :
    L.d.eval₂ ζ z = 0 := by
  by_contra ne
  obtain ⟨s,hs⟩ := lift_ordAff_pt (L := L) (point ζ z) (by rwa [point,Sp.toRingHom_pt])
  exact (m.val s z hs).1 h

/-- Denominator-cleared equation on X × line. -/
def arc (b : Bubble σ) : (Space F.X).Raw :=
  let p := (pullback.snd _ _ : Space F.X ⟶ _).spCoord
  A.toSeed.eqn (pullback.fst _ _) (p (promote k₀ b.Q)) (fun j ↦ p (promote k₀ (b.P j))) (p (promote k₀ b.R))

lemma reg_arc (b) :
    (((pullback.fst _ _) ≫ A.x).lineMap (PSpace.O1 _ ^ (F.r+2))).Reg (A.arc b) := by
  rw [comp_lineMap]
  exact A.toSeed.reg_eqn _ (fun _ _ ↦ regAt_spCoord ..)
    (fun _ _ _ ↦ regAt_spCoord ..) (fun _ _ ↦ regAt_spCoord ..)

lemma center_arc (j : σ) (hq : b.Q.eval 0 = 0) (hr : b.R.eval 0 = 0)
    (hj : (b.P j).eval 0 = 1) (hk : ∀ k, k ≠ j → (b.P k).eval 0 = 0) :
    (CuspBase.zero F.X).rawMap (A.arc b) = A.h j := by
  unfold arc
  simp only [Seed.rawMap_eqn, ← comp_spCoord, CuspBase.zero,pullback.lift_fst,pullback.lift_snd,
    spCoord_comp_map, coe_evalRingHom, eval_zero, hq, hr]
  rw [Seed.eqn, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [hj]
  · intro k _ ne
    simp [hk k ne]

lemma arc_scale (m : Match b l u) :
    (boxMap F.X.π (e := Sp.map C) l rfl).rawMap (A.arc b) =
      (pullback.snd _ _ ≫ l).spCoord (promote k₀ b.Q) *
        A.toSeed.equation (pullback.fst _ _) (pullback.snd _ _ ≫ u) P.s (P.t k₀ σ) := by
  have hm := m.comp (pullback.snd _ _ : (pullback F.X.π (l ≫ Sp.map C)) ⟶ _)
  simp only [arc, Seed.equation, Seed.rawMap_eqn, ← comp_spCoord, boxMap_fst,
    boxMap_snd, ← Seed.eqn_scale, mul_one, hm.s, hm.t]

lemma arc_pull (m : Match b l u)
    {Z : Scheme.{0}} {p : Z ⟶ A.S.X} {q : Z ⟶ T} (sq : IsPullback p q A.f u) :
    ∃ e : (p ≫ A.p) ≫ F.X.π = q ≫ l ≫ Sp.map C, (pullback.lift _ _ e).IsHypersurface
      ((boxMap F.X.π (e := Sp.map C) l rfl).rawMap (A.arc b)) := by
  rw [A.arc_scale m,mul_comm]
  obtain ⟨e,h⟩ := A.pull_eqn u m.over sq
  refine ⟨e,h.closed, fun z ↦ ?_⟩
  rw [h.stalk, Pi.mul_apply, Ideal.span_singleton_mul_right_unit ((m.comp _).unit z)]

variable [Analytic.Connectivity] [Betti.AnalyticMoves]

def slice (h : A.Safe u) (ov : u ≫ P.π k₀ σ = d) {Y : SFT T} {p : Y.X ⟶ A.S.X}
    (sq : IsPullback p Y.π A.f u) : A.family.Slice d Y where
  g := A.route h ov
  map := p
  over := by change p ≫ A.S.π = _; rw [← A.f_over,sq.w_assoc,ov]
  bij t := by
    have hu : (P.π k₀ σ).pt (u.pt t.val) = Sp.pt ζ := by
      rw [← Scheme.pt.pt_comp,ov,t.property]
    refine Eq.mpr (congrArg (Set.BijOn p.pt {x | Y.π.pt x = t.val}) ?_) (sq.bijOn_pt t.val)
    ext y
    change A.S.X.pt ℂ at y
    change (∃ _ : A.S.π.pt y = Sp.pt ζ, P.coord (A.f.pt y) = P.coord (u.pt t.val)) ↔
      A.f.pt y = u.pt t.val
    rw [← A.f_over,Scheme.pt.pt_comp]
    exact ⟨fun ⟨hy,e⟩ => P.coord_inj ζ hy hu e, fun e => by rw [e]; exact ⟨hu,rfl⟩⟩
  closed := by
    obtain ⟨_,hp⟩ := A.pull_eqn _ ov sq
    have := closed_prod hp.closed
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
    slice := A.slice h m.over sq
    eqn := A.arc_pull m sq }, cap⟩

end Trial

/-- For each farm, we can construct a tame family supporting recipes for
measuring curves that capture any prescribed finite tuple of loops. -/
public theorem farm_arc [Analytic.Connectivity] [Betti.AnalyticMoves]
    (bub : BubbleTheorem) [LineGeometry.Existence] (F : Farm ζ) :
    ∃ G : Orchard F,
      ∀ {x : G.good} {n : ℕ} (γ : Fin n → Curves.πpath x x),
        ∃ R : Recipe G, Captures R.slice.g γ := by
  have : Infinite k₀ := Infinite.of_injective (fun n : ℕ => (n:k₀)) Nat.cast_injective
  obtain ⟨σ,_,⟨A⟩⟩ := Trial.exists_trial F
  exact ⟨A.family,fun γ ↦ A.exists_recipe bub γ⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Cultivation
