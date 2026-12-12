module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Chern
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps

/-!
# Frames, cohomology and c₁

Raw sections of a line bundle can be used as discontinuous sections
in Godement cochains. The frames criterion is particularly convenient
for tracking cocycles: on overlaps, δ₀(frame) is independent of the
local regular frame.

We prove a bijection
```
    line bundles (not mod isomorphism!)
      ↔ 1-cocycles (not classes!) of the units sheaf,
```
for any ringed space here, descending to an isomorphism between
line bundles up to isomorphism and H¹ of the units. The strict form
reflects that our line bundles are themselves defined with discontinuous
trivializations.

Includes `ChernLaws`.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ## Low cochains over topological spaces -/

open Site

section
variable {B : (TopSite X).pt → Type*}

theorem global_eq_global (x : X) (s t : ∀ y, B y) :
    G.global s x = G.global t x ↔ ∀ᶠ y in 𝓝 x, s y = t y := by
  constructor
  · let h : (TopSite X).ptOver ⊤ x := ⟨trivial⟩
    rw [G.global_eq_germ s h, G.global_eq_germ t h, G.germ_eq]
    rintro ⟨U, u, _, _, e⟩
    change TopologicalSpace.Opens X at U
    filter_upwards [U.isOpen.mem_nhds u.down] with y hy
    exact e y ⟨hy⟩
  · intro h
    obtain ⟨U, sub, op, hx⟩ := mem_nhds_iff.mp h
    let u : (TopSite X).ptOver ⟨U, op⟩ x := ⟨hx⟩
    rw [G.global_eq_germ s u, G.global_eq_germ t u]
    exact G.germ_congr fun _ y => sub y.down

theorem exists_global [∀ x, Nonempty (B x)] (x : X) (b : G B x) :
    ∃ s : ∀ y, B y, G.global s x = b := by
  induction b using G.inductionOn with
  | of_germ U s u =>
    obtain ⟨t,e⟩ := TopSite.exists_extend s
    exact ⟨t, (G.global_eq_germ t u).trans (G.germ_congr e)⟩

end

variable (A : AbSh (TopSite X))

theorem δ0_eq_zero (x : X) (s : A.D0) :
    A.δ0 s x = 0 ↔ A.sheets.RegAt x s := by
  rw [AbSh.δ0_apply, sub_eq_zero]
  have e (t : A.D0) (ht : A.sheets.RegAt x t) :
      G.global t x = A.sheets.coact x (t x) := by
    obtain ⟨U,u,h⟩ := ht
    rw [G.global_eq_germ t (show (TopSite X).ptOver U x from ⟨u⟩)]
    exact (A.sheets.coact_good h _).symm
  refine ⟨fun hs => ?_, e s⟩
  obtain ⟨t,ht,h⟩ := A.sheets.exists_regAt (s x)
  refine ht.congr ((global_eq_global ..).mp ?_)
  rw [e t ht, h, hs]

theorem δ0_congr {x : X} {s t : A.D0} (h : ∀ᶠ y in 𝓝 x, s y = t y) :
    A.δ0 s x = A.δ0 t x := by
  rw [AbSh.δ0_apply, AbSh.δ0_apply, (global_eq_global ..).mpr h, h.self_of_nhds]

theorem δ1_congr {x : X} {v w : A.D1} (h : ∀ᶠ y in 𝓝 x, v y = w y) :
    A.δ1 v x = A.δ1 w x := by
  rw [AbSh.δ1_apply, AbSh.δ1_apply, (global_eq_global ..).mpr h, h.self_of_nhds]

theorem δ1_eq_zero {x : X} {v : A.D1} :
    A.δ1 v x = 0 ↔ ∃ s, ∀ᶠ y in 𝓝 x, A.δ0 s y = v y := by
  constructor
  · intro h
    obtain ⟨s,e⟩ := exists_global x (v x)
    refine ⟨s, (global_eq_global ..).mp ?_⟩
    rw [AbSh.δ1_apply, ← e, G.dup_global, G.map_global] at h
    change G.global (fun y => G.global s y - A.sheets.coact y (s y)) x = _
    rw [G.global_sub]
    symm
    apply sub_eq_zero.mp
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact h
  · rintro ⟨s,h⟩
    rw [← δ1_congr A h, A.δ1_δ0]
    rfl

/-! ## Strict cocycles -/

variable {R : RingSh (TopSite X)}

theorem frameZero_mul (u v : R.Rawˣ) :
    frameZero R (u * v) = frameZero R u + frameZero R v := rfl

theorem frameZero_inv_mul (u v : R.Rawˣ) :
    frameZero R (u⁻¹ * v) = frameZero R v - frameZero R u := by
  rw [mul_comm]; rfl

theorem frameZero_surj (s : R.unitsAb.D0) : ∃ u, frameZero R u = s := by
  let t : Π x : X, (R x)ˣ := fun x => Additive.toMul (s x)
  exact ⟨MulEquiv.piUnits.symm t, rfl⟩

variable {x : X} {u v : R.Rawˣ}

theorem ratio_reg :
    R.RegAt x (↑(u⁻¹) * v.val) ↔
      R.unitsAb.δ0 (frameZero R v) x = R.unitsAb.δ0 (frameZero R u) x := by
  change R.unitsAb.sheets.RegAt x (frameZero R (u⁻¹ * v)) ↔ _
  rw [← δ0_eq_zero, frameZero_inv_mul, map_sub, Pi.sub_apply, sub_eq_zero]

variable {L : LineBundle R}

theorem frame_criterion :
    L.RegAt x u ↔ R.unitsAb.δ0 (frameZero R u) x = frameCo L x := by
  rw [(L.exists_frame x).choose_spec.frame_iff, ratio_reg]; rfl

theorem frame_local (hu : L.RegAt x u) :
    ∀ᶠ y in 𝓝 x, R.unitsAb.δ0 (frameZero R u) y = frameCo L y :=
  hu.eventually.mono fun _ => frame_criterion.mp

@[simp] theorem δ1_frameCo (L : LineBundle R) :
    R.unitsAb.δ1 (frameCo L) = 0 :=
  funext fun x =>
    let ⟨_, h⟩ := L.exists_frame x
    (δ1_eq_zero _).mpr ⟨_, frame_local h⟩

def coAtlas (z : R.unitsAb.D1) (hz : R.unitsAb.δ1 z = 0) : LineBundle.Atlas R where
  Frame x u := ∀ᶠ y in 𝓝 x, R.unitsAb.δ0 (frameZero R u) y = z y
  eventually := eventually_eventually_nhds.mpr
  cover x := by
    obtain ⟨s,e⟩ := (δ1_eq_zero _).mp (congrFun hz x)
    obtain ⟨u,rfl⟩ := frameZero_surj s
    exact ⟨u,e⟩
  compat hu hv := ratio_reg.mpr (hv.self_of_nhds.trans hu.self_of_nhds.symm)

theorem frameCo_exists {z : R.unitsAb.D1} (hz : R.unitsAb.δ1 z = 0) :
    ∃ L : LineBundle R, frameCo L = z := by
  let a := coAtlas z hz
  refine ⟨a.line, funext fun x => ?_⟩
  obtain ⟨u,h⟩ := a.cover x
  rw [← frame_criterion.mp (a.regAt_line h)]
  change ∀ᶠ y in 𝓝 x, R.unitsAb.δ0 (frameZero R u) y = z y at h
  exact h.self_of_nhds

theorem frameCo_injective :
    Function.Injective (frameCo (R := R)) := by
  intro L M e
  refine LineBundle.ext_frame fun x => ?_
  obtain ⟨u,h⟩ := L.exists_frame x
  exact ⟨u,h,by rw [frame_criterion, ← e, ← frame_criterion]; exact h⟩

theorem frameCo_mul (L M : LineBundle R) :
    frameCo (L * M) = frameCo L + frameCo M := by
  funext x
  obtain ⟨u,hu⟩ := L.exists_frame x
  obtain ⟨v,hv⟩ := M.exists_frame x
  have h : (L * M).RegAt x ↑(u * v) := hu.mul hv
  rw [← frame_criterion.mp h, frameZero_mul, map_add, Pi.add_apply,
      frame_criterion.mp hu, frame_criterion.mp hv]
  rfl

theorem frameCo_principal (u : R.Rawˣ) :
    frameCo (LineBundle.principal R u) = R.unitsAb.δ0 (frameZero R u) :=
  funext fun x => (frame_criterion.mp (LineBundle.reg_principal R u x)).symm

@[simp] theorem frameCo_one : frameCo (1 : LineBundle R) = 0 := by
  simpa using (frameCo_mul (1 : LineBundle R) 1).symm

/-! ## On cohomology -/

theorem frameClass_mul (L M : LineBundle R) :
    frameClass (L * M) = frameClass L + frameClass M := by
  unfold frameClass
  rw [frameCo_mul, AbSh.clLow_add (δ1_frameCo L) (δ1_frameCo M)]

theorem frameClass_zero_iff :
    frameClass L = 0 ↔ ∃ u, LineBundle.principal R u = L := by
  rw [frameClass, AbSh.clLow_eq_zero (δ1_frameCo L)]
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨u,rfl⟩ := frameZero_surj v
    exact ⟨u, frameCo_injective ((frameCo_principal u).trans h)⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_, (frameCo_principal u).symm⟩

theorem frameClass_eq_iff {M : LineBundle R} :
    frameClass L = frameClass M ↔ L.Isomorphic M := by
  have e := frameClass_mul (M / L) L
  rw [div_mul_cancel] at e
  rw [e, eq_comm, add_eq_right, frameClass_zero_iff]
  exact exists_congr fun _ => eq_div_iff_mul_eq'

theorem frameClass_surj (c : R.unitsAb.H 1) :
    ∃ L : LineBundle R, frameClass L = c := by
  obtain ⟨z,hz,rfl⟩ := AbSh.clLow_surj c
  obtain ⟨L,rfl⟩ := frameCo_exists hz
  exact ⟨L,rfl⟩

/-! ## Functoriality -/

section UnitArrow
variable {S T : Site} {F : RingSh S} {H : RingSh T}

def unitsArr {p : Geom T S} (φ : RingSh.Map p F H) :
    F.unitsAb.Arrow H.unitsAb :=
  AbSh.Arrow.ofHom p φ.unitsAb

end UnitArrow

variable {f : C(X,Y)} {S : RingSh (TopSite Y)}
  (φ : RingSh.Map (TopSite.map f) S R)

theorem frameCo_map (L : LineBundle S) :
    (unitsArr φ).d1 (frameCo L) = frameCo (φ.lineMap L) := by
  funext x
  obtain ⟨u,hu⟩ := L.exists_frame (f x)
  let v := Units.map φ.rawMap.toMonoidHom u
  have hv : (φ.lineMap L).RegAt x ↑v := φ.regAt_lineMap hu
  have e : frameZero R v = (unitsArr φ).d0 (frameZero S u) := rfl
  rw [← frame_criterion.mp hv, e, AbSh.Arrow.δ0_d0,
      AbSh.Arrow.d1_apply, AbSh.Arrow.d1_apply]
  exact congrArg _ (frame_criterion.mp hu).symm

theorem frameClass_map (L : LineBundle S) :
    (unitsArr φ).H 1 (frameClass L) = frameClass (φ.lineMap L) := by
  unfold frameClass
  rw [AbSh.Arrow.H_clLow _ (δ1_frameCo L), frameCo_map]

/-! ## Changing constant-sheaf conventions

Here and later (also on other sites) we switch frequently between
constant `AbSh` and constant single-degree complexes in `CxSh`.
-/

namespace Constant

variable (P : Site) (M : Type*) [AddCommGroup M]

abbrev complex := CxSh.const P (Cx.single 0 M)
abbrev sheaf := AbSh.const P M
abbrev arrow {P : Site} {Q : Site} {M : Type*} {N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : Geom Q P) (a : M →+ N) : (sheaf P M).Arrow (sheaf Q N) :=
  AbSh.Arrow.const f a

def switch (i : ℤ) :
    (sheaf P M).H i ≃+ (complex P M).Rsections.H i where
  __ := (AbSh.single.toConst P 0 M).rg.H i
  invFun := (AbSh.single.fromConst P 0 M).rg.H i
  left_inv x := by
    change (AbSh.single.fromConst P 0 M).rg.H i ((AbSh.single.toConst P 0 M).rg.H i x) = _
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp,
      AbSh.single.fromConst_toConst, CxSh.Hom.rg_id, Cx.Hom.id_H]; rfl
  right_inv x := by
    change (AbSh.single.toConst P 0 M).rg.H i _ = _
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp,
      AbSh.single.toConst_fromConst, CxSh.Hom.rg_id, Cx.Hom.id_H]; rfl

variable {P M}

theorem switch_arrow {Q : Site} {N : Type*} [AddCommGroup N]
    (p : Geom Q P) (a : M →+ N) (i : ℤ) (x) :
    switch Q N i ((arrow p a).H i x) =
      (CxSh.Arrow.const p (Cx.single.map 0 a)).rg.H i (switch P M i x) :=
  Cx.Hom.H_square (f := ((arrow p a).single 0).rg)
    (g := (AbSh.single.toConst Q 0 N).rg)
    (f' := (AbSh.single.toConst P 0 M).rg)
    (g' := (CxSh.Arrow.const p (Cx.single.map 0 a)).rg) (by
      rw [← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow,
          ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp]
      exact congrArg _ (AbSh.single.toConst_natural 0 p a)) i x

end Constant

open Betti

section

variable (X) (M : Type) [AddCommGroup M] (i : ℤ)

def abBet : (Constant.sheaf (TopSite X) M).H i →+ cohom M X i :=
  (shBet _ _ _).comp (Constant.switch _ _ _).toAddMonoidHom

variable {X}

theorem abBet_apply (x) :
    abBet X M i x = shBet M X i (Constant.switch _ _ _ x) := rfl

theorem abBet_bijective (hx : BettiRegular X) :
    Function.Bijective (abBet X M i) := by
  have e : (abBet X M i : _ → _) =
      (shBet M X i) ∘ (Constant.switch (TopSite X) M i) := rfl
  rw [e]
  exact hx.bijective_shBet.comp (Constant.switch (TopSite X) M i).bijective

theorem zig_abBet (hx : BettiRegular X) (x) :
    ClassZig (abBet X M i x) (Constant.switch _ _ _ x) :=
  hx.zig_shBet (Constant.switch (TopSite X) M i x)

theorem abBet_pull (f : C(X,Y)) (hx : BettiRegular X) (hy : BettiRegular Y) (x) :
    abBet X M i ((Constant.arrow (TopSite.map f) (.id M)).H i x) =
      (Betti.pull M f).H i (abBet Y M i x) := by
  rw [abBet_apply, hx.shBet_eq]
  rw [Constant.switch_arrow, Cx.single.map_id]
  exact (zig_abBet M i hy x).pull f

theorem abBet_post {N : Type} [AddCommGroup N] (a : M →+ N) (hx : BettiRegular X) (x) :
    abBet X N i ((Constant.arrow (Geom.id (TopSite X)) a).H i x) =
      (Betti.post X a).H i (abBet X M i x) := by
  rw [abBet_apply, hx.shBet_eq]
  have e : (CxSh.Arrow.const (Geom.id (TopSite X)) (Cx.single.map 0 a)).rg =
      (theoryPost a).app (Opposite.op (TopCat.of X)) :=
    CxSh.Hom.rg_arrow ((Coeffs.Hom.const topSites (Cx.single.map 0 a)).app (TopCat.of X))
  rw [Constant.switch_arrow, e]
  exact (zig_abBet M i hx x).post a

end

/-! ## Exponential sequence compatibilities -/

def ringArr : S.toAbSh.Arrow R.toAbSh where
  base := TopSite.map f
  app x := (φ.stalk x).toAddMonoidHom
  map := φ.good

theorem intHom_natural :
    (intHom R).arrow.comp (Constant.arrow (TopSite.map f) (.id ℤ)) =
      (ringArr φ).comp (intHom S).arrow :=
  AbSh.Arrow.ext (TopSite.geom_ext fun _ => rfl) fun x =>
    heq_of_eq (AddMonoidHom.ext fun n => (map_intCast (φ.stalk x) n).symm)

open Analytic

section

variable [∀ x : X, Algebra ℂ (R x)] [∀ x : X, HolRing (R x)] [R.IsHol]
  [∀ y : Y, Algebra ℂ (S y)] [∀ y : Y, HolRing (S y)] [S.IsHol]

theorem expHom_natural (hφ : φ.IsHol) :
    (expHom R).arrow.comp (ringArr φ) =
      (unitsArr φ).comp (expHom S).arrow := by
  refine AbSh.Arrow.ext (TopSite.geom_ext fun _ => rfl) fun x => heq_of_eq ?_
  refine AddMonoidHom.ext fun a => ?_
  change stalkExp _ = Additive.ofMul _
  refine Additive.toMul.injective (Units.ext ?_)
  exact ((hφ x).map_op (fun z => en (z ())) (fun _ => a)).symm

theorem c1Ab_map (hφ : φ.IsHol) (L : LineBundle S) :
    c1Ab (φ.lineMap L) =
      (Constant.arrow (TopSite.map f) (.id ℤ)).H 2 (c1Ab L) := by
  unfold c1Ab
  rw [map_neg, ← frameClass_map]
  exact congrArg Neg.neg ((expExact S).conn_arrow (expExact R) _ _ _
    (intHom_natural φ) (expHom_natural φ hφ) ..)

theorem c1Ab_mul (L M : LineBundle R) :
    c1Ab (L * M) = c1Ab L + c1Ab M := by
  unfold c1Ab
  rw [frameClass_mul, map_add, neg_add]

theorem c1Ab_eq {L M : LineBundle R} (h : L.Isomorphic M) :
    c1Ab L = c1Ab M := by
  unfold c1Ab
  rw [frameClass_eq_iff.mpr h]

theorem c1Ab_range (c : (Constant.sheaf (TopSite X) ℤ).H 2) :
    (intHom R).H 2 c = 0 ↔ ∃ L : LineBundle R, c1Ab L = c := by
  refine ((expExact R).les.left (by decide : (1:ℤ) + 1 = 2) c).trans ?_
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨L,h⟩ := frameClass_surj (-y)
    exact ⟨L, by rw [c1Ab,h,map_neg,neg_neg]⟩
  · rintro ⟨L,rfl⟩
    exact ⟨-frameClass L, map_neg ..⟩

theorem c1Ab_zero_iff (L : LineBundle R) :
    c1Ab L = 0 ↔ ∃ y, (expHom R).H 1 y = frameClass L := by
  rw [c1Ab, neg_eq_zero]
  exact (expExact R).les.right _ _

end

section

variable [Plots X] [Plots Y]

abbrev HolLine (X : Type) [TopologicalSpace X] [Plots X] :=
  LineBundle (HolSheaf X)

theorem c1Hol_eq_abBet (L : HolLine X) :
    c1Hol L = abBet X ℤ 2 (c1Ab L) := rfl

theorem c1Hol_mul (L M : HolLine X) :
    c1Hol (L * M) = c1Hol L + c1Hol M := by
  simp only [c1Hol_eq_abBet, c1Ab_mul, map_add]

theorem c1Hol_eq {L M : HolLine X} (h : L.Isomorphic M) :
    c1Hol L = c1Hol M := by
  rw [c1Hol_eq_abBet, c1Hol_eq_abBet, c1Ab_eq h]

theorem c1Hol_pull (f : C(X,Y)) (hf : ∀ x, HolAt f x)
    (hx : BettiRegular X) (hy : BettiRegular Y) (L : HolLine Y) :
    c1Hol ((HolSheaf.map f hf).lineMap L) = pullH ℤ f 2 (c1Hol L) := by
  rw [c1Hol_eq_abBet, c1Hol_eq_abBet, c1Ab_map _ (HolSheaf.map_isHol f hf),
    abBet_pull ℤ 2 f hx hy, pullH_apply]

theorem c1Hol_zero_iff (hx : BettiRegular X) (L : HolLine X) :
    c1Hol L = 0 ↔ ∃ y, (expHom (HolSheaf X)).H 1 y = frameClass L := by
  rw [← c1Ab_zero_iff, c1Hol_eq_abBet]
  exact map_eq_zero_iff _ (abBet_bijective ℤ 2 hx).injective

end

/-! ## Schemes -/

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard

namespace AlgebraicGeometry.SFT
open CategoryTheory OAI.NumberTheory.Transcendence Analytic PeriodRelations.Picard

variable {S T : Scheme.{0}} (X : SFT S) (Y : SFT T)

theorem holLine_isomorphic (s : S.pt ℂ) {L M : X.X.Line} (h : L.Isomorphic M) :
    (X.holLine s L).Isomorphic (X.holLine s M) :=
  (X.π.anHolMap s).isomorphic_lineMap h

theorem holLine_pull (f : X.X ⟶ Y.X) (g : S ⟶ T)
    (w : f ≫ Y.π = X.π ≫ g) {s : S.pt ℂ} {t : T.pt ℂ} (e : g.pt s = t) (L : Y.X.Line) :
    X.holLine s (f.lineMap L) =
      (HolSheaf.map ⟨f.anSq g w e, f.continuous_anSq g w e⟩
        (f.regAt_anSq g w e)).lineMap (Y.holLine t L) := by
  let F := HolSheaf.map ⟨f.anSq g w e, f.continuous_anSq g w e⟩ (f.regAt_anSq g w e)
  refine LineBundle.ext_frame fun x => ?_
  obtain ⟨u,hu⟩ := L.exists_frame (f x.val.support)
  let v := Units.map (X.π.anHolMap s).rawMap.toMonoidHom
    (Units.map f.map𝒪.rawMap.toMonoidHom u)
  refine ⟨v, (X.π.anHolMap s).regAt_lineMap (hu.pull f _), ?_⟩
  have h' : L.RegAt (f.anSq g w e x).val.support ↑u := by
    simpa using hu
  have e' : v.val = F.rawMap ((Y.π.anHolMap t).rawMap ↑u) :=
    (f.anHolMap_naturality g w e _).symm
  rw [e']
  exact F.regAt_lineMap ((Y.π.anHolMap t).regAt_lineMap h')

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard
variable [Betti.AnRegular]

theorem ChernLaws.assemblyStep : ChernLaws where
  respects X s _ _ h := c1Hol_eq (X.holLine_isomorphic s h)
  mul X s L M := by
    unfold AlgebraicGeometry.SFT.c1
    rw [map_mul, c1Hol_mul]
  pull_sq X Y f g w s t e L := by
    unfold AlgebraicGeometry.SFT.c1
    rw [X.holLine_pull Y f g w e, c1Hol_pull _ _ (X.bettiRegular s) (Y.bettiRegular t)]

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard
