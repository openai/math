module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.PolynomialLift
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.BranchRefinement
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.FlagTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.FiberCoordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.LocalMarkings
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Curves.Taylor.Lift

/-!
# Lifting algebraic arcs

The sprig extension lemma applies directly (even without refining
the base), once we already have an algebraic displacement. This
suffices also to lift rays; and to lift polynomials, once their
coefficients are spread. All through a given marked point. Then
formal evolutions follow by uniqueness (including Roll).

Also the parameter chart on a patch, analogously to MarkedSystems.Glass
(adapting iso_view) via the analytic isomorphism property of scheme
charts.

For *Arithmetic estimates* §8.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open FormalFlags ReturnBounds
open scoped PowerSeries LaurentSeries

-- MarkedSystems: precaution against costly defeq checks
set_option maxHeartbeats 25000

namespace Patch

variable {σ : Type} {H J : Hall} {f : Hom J H} (B : Patch σ f)

open MvPolynomial in
lemma displace (rocks : Rocks)
    {L : Hall} (g : Pass L J)
    (S : PointedArc L) (a : σ → S.J.A) (ha : ∀ i, S.sect.ψ (a i) = 0) :
    ∃ (T : PointedArc L) (b : S.Amplifies T (.id _)) (u : Pass T.J J),
      u.comp T.sect = g ∧
      u.ψ.comp f.ψ = T.base.ψ.comp (g.ψ.comp f.ψ) ∧
      ∀ i, u.ψ (B.coord i) = T.base.ψ (g.ψ (B.coord i)) + b.g.ψ (a i) := by
  obtain ⟨T, b, u, eq, hu⟩ := S.branch rocks
    (eval₂Hom (S.base.ψ.comp (g.ψ.comp f.ψ)) fun i =>
      S.base.ψ (g.ψ (B.coord i)) + a i)
    _ B.et g (by apply MvPolynomial.ringHom_ext <;> simp [ha, S.sect_base_apply])
  have base (x) : b.g.ψ (S.base.ψ x) = T.base.ψ x :=
    DFunLike.congr_fun b.base_ψ x
  refine ⟨T, b, u, hu, RingHom.ext fun x => ?_, fun i => ?_⟩
  · simpa [base] using DFunLike.congr_fun eq (C x)
  · simpa [base] using DFunLike.congr_fun eq (X i)

end Patch

theorem Harbor.of_prerequisites (rocks : Rocks) : Harbor := by
  intro K _ D σ _ H J f B g S a ha
  rw [Desk.arrow_refl]
  exact B.displace rocks g S a ha

open Filter Polynomial

variable {K : IntermediateField ℚ ℂ} {σ : Type}

lemma Desk.eventually_polynomial [Calendar] (p : Polynomial K) :
    ∀ᶠ D : Desk K in atTop, ∃ q, Polynomial.map D.val q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp,hq] with D h k
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := k
    exact ⟨a+b,Polynomial.map_add _⟩
  | monomial n x =>
    filter_upwards [Desk.eventually_value x] with D h
    obtain ⟨a,rfl⟩ := h
    exact ⟨monomial n a,map_monomial ..⟩

lemma ray_starts_polynomial (b : σ → ℚ) : Starts (ray (K := K) b) :=
  fun i => by simp [ray]

namespace Patch

variable {H J : Hall} {f : Hom J H} {D D' : Desk K}
  {a : σ → Polynomial K}

lemma lift_at (rocks : Rocks) (B : Patch σ f) (g : Pass D J)
    (ha : Starts a)
    (h : D ≤ D') (b : σ → Polynomial D'.A)
    (hb : ∀ i, (b i).map D'.val = a i) :
    ∃ (S : PointedArc D') (u : Pass S.J J), B.Lifts g a h S u := by
  obtain ⟨S⟩ := PointedArc.exists_sprig rocks D'
  obtain ⟨T, c, u, center, fixed, coord⟩ := B.displace rocks
    (g.comp (Desk.arrow h)) S (fun i => (b i).eval₂ S.base.ψ S.tip) fun i => by
      rw [hom_eval₂, S.cut, eval₂_at_zero, RingHom.comp_apply, S.sect_base_apply]
      apply D'.inj
      rw [map_zero D'.val, ← coeff_map, hb, coeff_zero_eq_eval_zero]
      exact ha i
  refine ⟨T, u, center, fixed, fun i => ⟨b i, hb i, ?_⟩⟩
  rw [coord i, hom_eval₂, c.tip, c.base_ψ]
  rfl

lemma lift [Calendar] [Finite σ] (rocks : Rocks) (B : Patch σ f) (g : Pass D J)
    (ha : Starts a) :
    ∃ (D' : Desk K) (h : D ≤ D') (S : PointedArc D') (u : Pass S.J J),
      B.Lifts g a h S u := by
  let : Nonempty (Desk K) := ⟨D⟩
  obtain ⟨D', h, hh⟩ := ((eventually_ge_atTop D).and
    (eventually_all.mpr fun i => Desk.eventually_polynomial (a i))).exists
  choose b hb using hh
  exact ⟨D', h, B.lift_at rocks g ha h b hb⟩

lemma lift_ray (rocks : Rocks) (B : Patch σ f) (g : Pass D J)
    (b : σ → ℚ) :
    ∃ (S : PointedArc D) (u : Pass S.J J), B.Lifts g (ray b) le_rfl S u :=
  B.lift_at rocks g (ray_starts_polynomial _) le_rfl
    (fun i => C (algebraMap ℚ D.A (b i)) * X) fun i => by
      have e := DFunLike.congr_fun (Subsingleton.elim (D.val.comp (algebraMap ℚ D.A))
        (algebraMap ℚ K)) (b i)
      rw [RingHom.comp_apply] at e
      rw [Polynomial.map_mul, map_C, map_X, e]
      rfl

variable {B : Patch σ f} {g : Pass D J} {h : D ≤ D'}
  {S : PointedArc D'} {u : Pass S.J J}

lemma Formal.unique {r s} (hr : B.Formal g a r) (hs : B.Formal g a s) : r = s := by
  let φ := MvPolynomial.eval₂Hom f.ψ B.coord
  let := φ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial σ H.A) J.A := B.et.formallyEtale
  have e : r.comp φ = s.comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simpa [φ] using DFunLike.congr_fun (hr.base.trans hs.base.symm) x
    · simp [φ, hr.coord, hs.coord]
  exact Curves.Taylor.ext (MvPolynomial σ H.A) (fun x => DFunLike.congr_fun e x)
    (DFunLike.congr_fun (hr.init.trans hs.init.symm))

lemma Lifts.formal (l : B.Lifts g a h S u) {r} (hr : S.Formal r) :
    B.Formal g a (r.comp u.ψ) where
  init := by
    rw [← RingHom.comp_assoc, hr.init, RingHom.comp_assoc]
    rw [show S.sect.ψ.comp u.ψ = (Desk.arrow h).ψ.comp g.ψ from
      congrArg (fun p => p.ψ) l.center, ← RingHom.comp_assoc, Desk.val_comp]
  base := by
    rw [RingHom.comp_assoc, l.fixed, ← RingHom.comp_assoc, hr.base]
    exact RingHom.ext fun x => congrArg PowerSeries.C (Desk.arrow_val h _)
  coord i := by
    obtain ⟨b, hb, e⟩ := l.disp i
    rw [RingHom.comp_apply, e, map_add, hom_eval₂, hr.base, hr.tip,
      ← RingHom.comp_apply, hr.base, RingHom.comp_apply, Desk.arrow_val,
      ← eval₂_map, eval₂_C_X_eq_coe, hb]

variable {p : ℕ} [Fact p.Prime] {n : Type} [DecidableEq n] [Fintype n]
  {X : Panel p J n}

lemma HasArcFlag.arc {F} (h : B.HasArcFlag g X a F) {r} (hr : B.Formal g a r) :
    X.ArcFlag r F := by
  obtain ⟨_,t,f⟩ := h
  exact t.unique hr ▸ f

lemma Lifts.flag [AlgebraicFlagLaws] (hX : X.Sound) (l : B.Lifts g a h S u) (F) :
    B.HasArcFlag g X a F ↔ S.HasArcFlag (X.pull u) F := by
  obtain ⟨r,hr⟩ := S.formal.exists
  exact ⟨fun z => ⟨r, hr, (Panel.arcFlag_pull hX u).mpr (z.arc (l.formal hr))⟩,
    fun z => ⟨_, l.formal hr, (Panel.arcFlag_pull hX u).mp (z.arc hr)⟩⟩

variable [Calendar] [Finite σ] (B g)

lemma formal (rocks : Rocks) (ha : Starts a) :
    ∃! r, B.Formal g a r := by
  obtain ⟨_, _, S, _, l⟩ := B.lift rocks g ha
  obtain ⟨_,t⟩ := S.formal.exists
  exact ⟨_, l.formal t, fun _ h => h.unique (l.formal t)⟩

lemma hasArcFlag (rocks : Rocks) (ha : Starts a) :
    ∃! F, B.HasArcFlag g X a F := by
  obtain ⟨r,t⟩ := (B.formal g rocks ha).exists
  obtain ⟨F,hf,u⟩ := X.arcFlag r
  exact ⟨F, ⟨r, t, hf⟩, fun _ h => u _ (h.arc t)⟩

lemma passage [AlgebraicFlagLaws] (rocks : Rocks) :
    B.Passage g where
  lift := B.lift rocks g
  radial := B.lift_ray rocks g
  unique_formal := B.formal g rocks
  formal l t := l.formal t
  unique_flag ha _ := B.hasArcFlag g rocks ha
  flag _ hX := Lifts.flag hX

end Patch

theorem Ferry.of_prerequisites (rocks : Rocks) [Calendar] [AlgebraicFlagLaws] :
    Ferry where
  passage _ _ := Patch.passage _ _ rocks

namespace Patch

open _root_.AlgebraicGeometry Analytic _root_.Topology

variable {H J : Hall} {f : Hom J H}

private lemma restrictLoc {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (h : IsLocalHomeomorph g)
    (S : Set X) (T : Set Y) (e : ∀ x, x ∈ S ↔ g x ∈ T) :
    IsLocalHomeomorph (fun x : S => (⟨g x.val, (e _).mp x.property⟩ : T)) := by
  obtain rfl : S = g ⁻¹' T := Set.ext e
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨U,o,u,inj⟩ := h.isLocallyInjective x
  let p := T.restrictPreimage g
  have c : Continuous p := h.continuous.restrictPreimage
  have op : IsOpenMap p := h.isOpenMap.restrictPreimage _
  refine ⟨_, (o.preimage continuous_subtype_val).mem_nhds u,
    .of_continuous_injective_isOpenMap (c.comp continuous_subtype_val) ?_
      (op.comp (o.preimage continuous_subtype_val).isOpenMap_subtype_val)⟩
  intro a b eq
  exact Subtype.ext (Subtype.ext (inj a.property b.property (congrArg Subtype.val eq)))

private abbrev Slice (f : Hom J H) (y : H.Pt) :=
  {x : J.Mark // f.pt (J.loc x) = y}

private lemma sits (f : Hom J H) (y : H.Pt) (x : J.Mark) :
    f.pt (J.loc x) = y ↔
    (Sp.map f.ψ).pt (Sp.pt (J.eval x)) = y.pt := by
  -- cf. ReturnBounds.Local pt_eq
  rw [Sp.map_pt, Sp.toRingHom_pt]
  exact Sol.pt_injective.eq_iff.symm

private def site (f : Hom J H) (y : H.Pt) (x : Slice f y) :
    (Sp.map f.ψ).An y.pt :=
  ⟨Sp.pt (J.eval x.val), (sits _ _ _).mp x.property⟩

private lemma site_local (f : Hom J H) (y : H.Pt) :
    IsLocalHomeomorph (site f y) :=
  restrictLoc (local_mark J) {x | f.pt (J.loc x) = y}
    {z | (Sp.map f.ψ).pt z = y.pt} (sits f y)

private def pos (B : Patch σ f) {y : H.Pt} (x : (Sp.map f.ψ).An y.pt) (i : σ) : ℂ :=
  x.val.eval (Sp.raw (B.coord i))

private lemma pos_site (B : Patch σ f) (y : H.Pt) (x : Slice f y) :
    B.pos (site f y x) = view B.coord x.val := by
  funext i
  rw [pos, Sp.eval_raw, site]
  dsimp only
  rw [Sp.toRingHom_pt]
  rfl

open MvPolynomial in
private lemma pos_iso [Fintype σ] (B : Patch σ f) {y : H.Pt}
    (x : (Sp.map f.ψ).An y.pt) :
    HolIsoAt B.pos x := by
  have hp : f.ψ.FinitePresentation := by
    let i := eval₂Hom f.ψ B.coord
    let := i.toAlgebra
    have : Algebra.Etale (MvPolynomial σ H.A) J.A := B.et
    rw [← show i.comp (algebraMap H.A (MvPolynomial σ H.A)) = f.ψ from
      RingHom.ext fun a => eval₂Hom_C _ _ _]
    exact (show i.FinitePresentation from
      inferInstanceAs (Algebra.FinitePresentation (MvPolynomial σ H.A) J.A)).comp
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  exact (Sp.chart_map hp (z := B.coord) B.et.formallyEtale _).holIsoAt_an
    (fun i => Sp.raw (B.coord i)) (fun _ => Sp.regAt_raw ..)

lemma localHomeo [Finite σ] (B : Patch σ f) (y : H.Pt) :
    IsLocalHomeomorph (fun x : {x : J.Mark // f.pt (J.loc x) = y} =>
      view B.coord x.val) := by
  let := Fintype.ofFinite σ
  have eq : B.pos ∘ site f y = _ := funext (pos_site B y)
  rw [← eq]
  exact (HolIsoAt.isLocalHomeomorph B.pos_iso).comp (site_local f y)

lemma exists_chart [Fintype σ] (B : Patch σ f) (y : J.Mark) :
    ∃ z, B.Chart y z := by
  let b := f.pt (J.loc y)
  have lh : IsLocalHomeomorph (fun x : Slice f b => B.diff y x.val) :=
    (Homeomorph.subRight (view B.coord y)).isLocalHomeomorph.comp (B.localHomeo b)
  obtain ⟨e, ey, eq⟩ := lh ⟨y,rfl⟩
  have d (x) : B.diff y x.val = e x := congrFun eq x
  have o : e ⟨y,rfl⟩ = 0 := by rw [← d]; ext; simp [diff]
  have o' : 0 ∈ e.target := o ▸ e.map_source ey
  refine ⟨fun t => (e.symm t).val, ?_, ?_, ?_⟩
  · rw [← o, e.left_inv ey]
  · filter_upwards [e.open_target.mem_nhds o'] with t ht
    have c := e.symm.continuousAt ht
    refine ⟨continuous_subtype_val.continuousAt.comp c, (e.symm t).property,
      (d _).trans (e.right_inv ht), fun r => holAt_iff.mp ?_⟩
    have h : HolAt (site f b ∘ e.symm) t := by
      apply ((pos_iso B _).holImmersionAt.regAt_comp_iff
        ((site_local f b).continuous.continuousAt.comp c)).mp
      have a : HolAt (fun u => u + view B.coord y) t :=
        holAt_iff.mpr (analyticAt_id.add analyticAt_const)
      apply a.congr
      filter_upwards [e.open_target.mem_nhds ht] with u hu
      refine Eq.trans ?_ (pos_site B b (e.symm u)).symm
      exact (sub_eq_iff_eq_add.mp ((d _).trans (e.right_inv hu))).symm
    apply (((Sp.regAt_toRingHom _).comp h.subtype_val).apply r).congr
    exact .of_forall fun u => DFunLike.congr_fun (Sp.toRingHom_pt _) r
  · rw [nhdsWithin_eq_map_subtype_coe (show y ∈ B.fiber y from rfl),
      eventually_map]
    filter_upwards [e.open_source.mem_nhds ey] with x hx
    rw [d x, e.left_inv hx]

end Patch

theorem Torch.of_prerequisites : Torch where
  coords := Patch.localHomeo

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
