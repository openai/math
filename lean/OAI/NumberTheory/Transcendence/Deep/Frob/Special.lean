module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Integral
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Pairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodPairing

/-!
# Special morphisms

This file continues to work with an abstract `Op`. Introduces
`Op.Multiplicative`, compatibility with cup for singles. For good
schemes in an adic setting applies the operations to special fiber
maps at all thicknesses, obtaining functorial pullback operations on
absolute de Rham cohomology. Relates to integral Frobenius `AbsPhi`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Cell
attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg Cx.H Cx.Pairing.H


section
variable {J : Type} [SmallCategory J] {i j k : ℤ}

namespace Coeffs
variable {S T : Sites J}

def hsingle (M : Coeffs S) (a : J) (i) :
    M.hcell (single a) i ≃+ (M.obj a).Rsections.H i :=
  Cx.isoH (cohSingleIso _ _) i

lemma Arrow.hsingle {M : Coeffs S} {N : Coeffs T} (u : M.Arrow N) (a : J) (i) (x) :
    N.hsingle a i (u.hcell (single a) i x) =
      (u.app a).rg.H i (M.hsingle a i x) :=
  Cx.Hom.H_square (cohSingleIso_nat _ u.rg _) i x

end Coeffs

namespace CDGACoeffs
variable {S T : Sites J}

def hcup (M : CDGACoeffs S) {a : J} (e : i + j = k)
    (x : M.cx.hcell (single a) i) (y : M.cx.hcell (single a) j) :
    M.cx.hcell (single a) k :=
  (M.cx.hsingle a k).symm <|
    (M.obj a).cup.rg.H e (M.cx.hsingle a i x) (M.cx.hsingle a j y)

lemma hsingle_hcup (M : CDGACoeffs S) (a : J) (e : i + j = k) (x y) :
    M.cx.hsingle a k (M.hcup e x y) =
      (M.obj a).cup.rg.H e (M.cx.hsingle a i x) (M.cx.hsingle a j y) :=
  AddEquiv.apply_symm_apply ..

lemma Arrow.hcup {M : CDGACoeffs S} {N : CDGACoeffs T} (u : M.Arrow N)
    (a : J) (e : i + j = k) (x y) :
    u.cx.hcell (single a) k (M.hcup e x y) =
      N.hcup e (u.cx.hcell _ i x) (u.cx.hcell _ j y) := by
  apply (N.cx.hsingle a k).injective
  rw [u.cx.hsingle, hsingle_hcup, hsingle_hcup, u.cx.hsingle, u.cx.hsingle]
  exact (u.app a).cup.rg.H e ..

end CDGACoeffs

namespace LogFam
variable {S T : LogSch}

def hcup (F : J ⥤ LogFam S) {a : J} (e : i + j = k)
    (x : hcell F (single a) i) (y : hcell F (single a) j) :
    hcell F (single a) k :=
  (forms F).hcup e x y

lemma DMap.hcup {F : J ⥤ LogFam S} {G : J ⥤ LogFam T}
    {u : S ⟶ T} (f : DMap F G u) (a : J) (e : i + j = k) (x y) :
    f.hcell (single a) k (hcup G e x y) =
      hcup F e (f.hcell _ i x) (f.hcell _ j y) :=
  f.formsMap.arrow.hcup a e x y

end LogFam
end

namespace Deep.Crys

open LogFam LogSch

structure Op.Multiplicative (o : Op) : Prop where
  pull_cup {J : Type} [SmallCategory J] {a b : Base}
    {F : J ⥤ LogFam a.S} {G : J ⥤ LogFam b.S}
    {X : Model a F} {Y : Model b G}
    (f : X.Map Y) (h : HasCoord G)
    (s : J) {i j k} (e : i + j = k) (x y) :
    o.pull f h (single s) k (hcup G e x y) =
      hcup F e (o.pull f h _ i x) (o.pull f h _ j y)

end Deep.Crys

namespace LogFam

lemma DMap.IsBC.of_right
    {J : Type*} [Category* J] {S T U : LogSch}
    {F : J ⥤ LogFam S} {G : J ⥤ LogFam T} {H : J ⥤ LogFam U}
    {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}
    {f : DMap F G u} {g : DMap G H v} {h : DMap F H w}
    (hh : h.IsBC) (hg : g.IsBC)
    (e : u ≫ v = w) (eh : ∀ j, (f.app j).hom ≫ (g.app j).hom = (h.app j).hom) :
    f.IsBC := by
  subst w
  have hu := hh.base.of_comp hg.base
  refine ⟨hu, fun j => ⟨.of_comp ?_ (hg.app j).strict, hu,
    .of_right ?_ (congrArg LogSch.Hom.hom (f.app j).w) (hg.app j).sq⟩⟩
  · rw [eh]; exact (hh.app j).strict
  · rw [← LogSch.comp_hom, eh]
    exact (hh.app j).sq

end LogFam

namespace Deep.Crys

open LogFam LogSch

variable {J : Type} [SmallCategory J] {R k : Type} [CommRing R] [CommRing k] {p : ℕ}

structure Red (p : ℕ) (R k : Type) [CommRing R] [CommRing k] where
  σ : R →+* k
  surj : Function.Surjective σ
  ker : RingHom.ker σ = Ideal.span {(p : R)}

namespace Red
variable (b : Red p R k)

include b in
lemma zero : (p : k) = 0 := by
  rw [← map_natCast b.σ, ← RingHom.mem_ker, b.ker]
  exact Ideal.mem_span_singleton_self _

abbrev red (n : ℕ) : ModPower p R (n + 1) →+* k :=
  ModPower.factor p b.σ (by simp [b.zero])

lemma red_ker (n) :
    RingHom.ker (b.red n) = Ideal.span {(p : ModPower p R (n + 1))} := by
  apply le_antisymm
  · rintro y h
    obtain ⟨x, rfl⟩ := ModPower.mk_surjective p _ y
    rw [RingHom.mem_ker, red, ModPower.factor_mk, ← RingHom.mem_ker, b.ker,
      Ideal.mem_span_singleton] at h
    rw [Ideal.mem_span_singleton, ← map_natCast (ModPower.mk p (R := R) _)]
    exact map_dvd _ h
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, b.zero]

variable [Fact p.Prime]

@[implicit_reducible]
def data (n) : Data (ModPower p R (n + 1)) k :=
  .thick (ModPower.isNilpotent ..) (b.red n) (fun y => by
    obtain ⟨x, rfl⟩ := b.surj y
    exact ⟨ModPower.mk p _ x, ModPower.factor_mk ..⟩) (b.red_ker n)

lemma data_red (n) : (b.data n).red = b.red n := rfl

lemma data_pd (n) : (b.data n).pd =
    MainPD.canon (ModPower.isNilpotent ..) := rfl

def down {m n : ℕ} (e : m ≤ n) : (b.data m).base ⟶ (b.data n).base :=
  (b.data n).map (b.data m)
    (ModPower.down p (Nat.succ_le_succ e)) (by rw [data_pd, data_pd]; exact MainPD.canon_compatible ..) (.id _)
    (ModPower.hom_ext (by simp [data_red, red]))

lemma down_sp {m n : ℕ} (e : m ≤ n) : (b.down e).sp = 𝟙 (units (Sp k)) := by
  change unitsMap (Sp.map (RingHom.id k)) = _
  simp

end Red

/-- Adic diagram with a specified reduction. -/
structure SpModel (b : Red p R k) (D : J ⥤ SchFT R) where
  tower : Tower p D := default
  coord : HasCoord (Fam D)
  complete : Complete p D
  special : J ⥤ LogFam (units (Sp k))
  ι : DMap special (Fam D) (unitsMap (Sp.map b.σ))
  bc : ι.IsBC

namespace SpModel

variable [Fact p.Prime] {b : Red p R k}
variable {D E F : J ⥤ SchFT R}
variable (X : SpModel b D) (Y : SpModel b E) (Z : SpModel b F)

@[implicit_reducible]
def model (n) : Model (b.data n).base (Fam (X.tower.diag n)) where
  special := X.special
  ι := X.tower.lift X.ι (b.red n) (ModPower.factor_comp_mk ..)
  bc := X.bc.of_right (X.tower.bc n)
    (by
      change unitsMap (Sp.map (b.red n)) ≫ _ = _
      rw [← unitsMap_comp, ← Sp.map_comp, Red.red, ModPower.factor_comp_mk])
    (X.tower.lift_hom X.ι (b.red n) (ModPower.factor_comp_mk ..))
  cancel j := (X.tower.coord X.coord n j).cancel

@[reassoc] lemma model_hom (n j) :
    ((X.model n).ι.app j).hom ≫ ((X.tower.map n).app j).hom = (X.ι.app j).hom :=
  X.tower.lift_hom X.ι (b.red n) (ModPower.factor_comp_mk ..) j

abbrev Arrow := DMap X.special Y.special (𝟙 _)

def map (f : X.Arrow Y) (n) : (X.model n).Map (Y.model n) := ⟨𝟙 _, f⟩

@[simp] lemma map_app (f : X.Arrow Y) (n j) :
    (X.map Y f n).app j = (f.app j).hom := rfl

variable {m n : ℕ}

abbrev down (e : m ≤ n) : (X.model m).Map (X.model n) :=
  (X.model m).ofLift (X.model n) (b.down e) (X.tower.down e)

lemma down_app (e : m ≤ n) (j) : (X.down e).app j = 𝟙 _ := by
  let d : (X.model m).Map (X.model n) :=
    ⟨b.down e, (.ofHom (𝟙 X.special) : DMap ..).castBase (b.down_sp e).symm⟩
  have hd (j) : d.app j = 𝟙 _ := rfl
  have h : X.down e = d := by
    refine Model.Map.ext_bc (X.tower.bc n) rfl ?_
    intro j
    calc
      _ = ((X.model m).ι.app j).hom ≫ ((X.tower.down e).app j).hom ≫
          ((X.tower.map n).app j).hom :=
        Model.ofLift_app_assoc (X := X.model m) (Y := X.model n) (b.down e) (X.tower.down e) j _
      _ = ((X.model m).ι.app j).hom ≫ ((X.tower.map m).app j).hom :=
        congrArg (((X.model m).ι.app j).hom ≫ ·) (X.tower.down_hom e j)
      _ = (X.ι.app j).hom := X.model_hom m j
      _ = _ := ((Category.id_comp _).trans (X.model_hom n j)).symm
  rw [h, hd]

lemma square (f : X.Arrow Y) (e : m ≤ n) :
    (X.map Y f m).trans (Y.down e) =
      (X.down e).trans (X.map Y f n) :=
  Model.Map.ext
    ((Category.id_comp (b.down e)).trans (Category.comp_id _).symm)
    (fun j => by rw [Model.Map.trans_app, Model.Map.trans_app, down_app, down_app,
      map_app, map_app, Category.id_comp, Category.comp_id])

variable (o : Op)

abbrev step (f : X.Arrow Y) (A : Cell J) (i : ℤ) (n) :
    H (Y.tower.diag n) A i →+ H (X.tower.diag n) A i :=
  o.pull (X.map Y f n) (Y.tower.coord Y.coord n) A i

lemma step_smul (f : X.Arrow Y) (A : Cell J) (i : ℤ) (n)
    (a : ModPower p R (n + 1)) (x) :
    X.step Y o f A i n (a • x) = a • X.step Y o f A i n x :=
  o.pull_smul_data (b.data n) (b.data n) (X.map Y f n) (Y.tower.coord Y.coord n) A i a x

lemma exists_pull (f : X.Arrow Y) (A : Cell J) (i : ℤ) :
    ∃ s : H E A i →ₗ[R] H D A i,
      ∀ x n, X.tower.cut A i n (s x) =
        X.step Y o f A i n (Y.tower.cut A i n x) :=
  X.complete.exists_integral (.id _)
    (fun n => (X.step Y o f A i n).comp (Y.tower.cut A i n).toAddMonoidHom)
    (by simp [LinearMap.map_smulₛₗ, step_smul])
    (fun x {m n} e => by
      have q : X.step Y o f A i m
          ((Y.tower.down e).hcell A i (Y.tower.cut A i n x)) =
          (X.tower.down e).hcell A i (X.step Y o f A i n (Y.tower.cut A i n x)) :=
        o.pull_square (X.square Y f e)
          (Y.tower.coord Y.coord _) (Y.tower.coord Y.coord _) A i _
      rw [Tower.down_hcell] at q
      exact q.symm)

/-- Integral pullback on de Rham cohomology along a special map. -/
def pull (f : X.Arrow Y) (A : Cell J) (i : ℤ) : H E A i →ₗ[R] H D A i :=
  (X.exists_pull Y o f A i).choose

variable {A : Cell J} {i : ℤ}

lemma cut_pull (f : X.Arrow Y) (x : H E A i) (n) :
    X.tower.cut A i n (X.pull Y o f A i x) =
      X.step Y o f A i n (Y.tower.cut A i n x) :=
  (X.exists_pull Y o f A i).choose_spec x n

lemma pull_comp (f : X.Arrow Y) (g : Y.Arrow Z) (h : X.Arrow Z)
    (e : ∀ j, (h.app j).hom = (f.app j).hom ≫ (g.app j).hom)
    (x : H F A i) :
    X.pull Z o h A i x = X.pull Y o f A i (Y.pull Z o g A i x) := by
  refine X.complete.ext X.tower (fun n => ?_)
  have eq : X.map Z h n = (X.map Y f n).trans (Y.map Z g n) :=
    Model.Map.ext (Category.id_comp (𝟙 (b.data n).base)).symm e
  rw [cut_pull, cut_pull, cut_pull, step, eq, o.pull_trans _ _ (Y.tower.coord Y.coord n)]
  rfl

section Lift
variable (f : X.Arrow Y)
  (g : DMap (Fam D) (Fam E) (𝟙 _))
  (e : ∀ j, (f.app j).hom ≫ (Y.ι.app j).hom = (X.ι.app j).hom ≫ (g.app j).hom)

include e in
lemma pull_lift (x : H E A i) :
    X.pull Y o f A i x = g.hcell A i x := by
  refine X.complete.ext X.tower (fun n => ?_)
  let k := (Y.tower.bc n).lift (g.comp (X.tower.map n)) (𝟙 _) (by simp)
  have kk (j) : (k.app j).hom ≫ ((Y.tower.map n).app j).hom =
      ((X.tower.map n).app j).hom ≫ (g.app j).hom :=
    (Y.tower.bc n).lift_hom ..
  have eq : X.map Y f n = (X.model n).ofLift (Y.model n) (𝟙 _) k :=
    Model.Map.ext_bc (Y.tower.bc n) rfl (fun j => by
      rw [map_app, Model.ofLift_app_assoc, kk, model_hom_assoc, model_hom, e])
  rw [cut_pull, step, eq, o.pull_ofLift, Tower.cut_apply, Tower.cut_apply]
  rw [← AddMonoidHom.comp_apply, ← DMap.hcell_comp, DMap.hcell_congr _ (g.comp _) kk,
    DMap.hcell_comp, AddMonoidHom.comp_apply]

end Lift

omit [Fact p.Prime] in
lemma cut_cup (a : J) {j l} (e : i + j = l) (x y) (n) :
    X.tower.cut (single a) l n (hcup (Fam D) e x y) =
      hcup _ e (X.tower.cut _ _ n x) (X.tower.cut _ _ n y) :=
  (X.tower.map n).hcup a e x y

lemma pull_cup (m : o.Multiplicative)
    (f : X.Arrow Y) (a : J) {j l} (e : i + j = l) (x y) :
    X.pull Y o f (single a) l (hcup (Fam E) e x y) =
      hcup (Fam D) e (X.pull Y o f _ i x) (X.pull Y o f _ j y) := by
  refine X.complete.ext X.tower (fun n => ?_)
  rw [cut_pull, cut_cup, cut_cup, cut_pull, cut_pull]
  exact m.pull_cup (X.map Y f n) (Y.tower.coord Y.coord n) a e ..

end SpModel

variable [Fact p.Prime] {b : Red p R k}

namespace Red
variable (b : Red p R k)

omit [Fact p.Prime] in
include b in
lemma modp : (units (Sp k)).IsMod p :=
  Scheme.natCast_zero_Sp p b.zero

def lift (n) (r : Power p R) : (b.data n).base.Lift p :=
  let s := r.pad (n + 1)
  (b.data n).lift
    (by rw [b.data_pd]; simp) s.φ
    (by rw [b.data_pd]; exact MainPD.canon_compatible ..)
    (by rw [b.data_pd]; simpa only [MainPD.canon_ideal, Ideal.mem_span_singleton] using s.modp)

end Red

/-! ### Prime compatibility -/

section

variable {a : Base} {F : J ⥤ LogFam a.S} {T : LogSch} {G : J ⥤ LogFam T}
  (l : a.Lift p) {X : Model a F} {u : a.S ⟶ T}
  {g : DMap F G u} (hg : g.IsBC) (eu : l.φ.hom ≫ u = u)
  (f : X.Map X) (eb : f.base = 𝟙 _)
  (ef : ∀ j, f.app j ≫ (X.ι.app j).hom ≫ (g.app j).hom =
    LogSch.frob p (l.modp.map (X.special.obj j).π) ≫
    (X.ι.app j).hom ≫ (g.app j).hom)

include hg eu eb ef in
lemma Op.pull_eq_abs (o : Op) (h : HasCoord F) (A : Cell J) (i) (x) :
    o.pull f h A i (g.hcell A i x) = o.abs l h A i (g.hcell A i x) := by
  let k := hg.lift g _ eu
  have fac : f.trans (X.ofLift X l.φ k) = l.map X := by
    refine Model.Map.ext_bc hg ?_ (fun j => ?_)
    · rw [Model.Map.trans_base, eb, Category.id_comp]
      rfl
    · rw [Model.Map.trans_app, Category.assoc, Model.ofLift_app_assoc,
        DMap.IsBC.lift_hom, ef]
      rfl
  rw [o.abs_eq l X, ← fac, o.pull_trans _ _ h, o.pull_ofLift, AddMonoidHom.comp_apply,
    ← AddMonoidHom.comp_apply (k.hcell ..), ← DMap.hcell_comp,
    DMap.hcell_congr (g.comp k) g (hg.lift_hom g _ eu)]

end

namespace SpModel

variable {D : J ⥤ SchFT ℤ_[p]} {E : J ⥤ SchFT R} {σ : ℤ_[p] →+* R}

lemma pull_prime (Y : SpModel b E) (r : Power p R)
    (c : SFT.CartNat (Sp.map σ) E D)
    (f : Y.Arrow Y)
    (e : ∀ j, (f.app j).hom ≫ (Y.ι.app j).hom ≫ (c.units.app j).hom =
      frob p (b.modp.map (Y.special.obj j).π) ≫
        (Y.ι.app j).hom ≫ (c.units.app j).hom)
    {o : Op} {A : Cell J} {i : ℤ} (ψ : AbsPhi o (Power.zp p) D A i) (x) :
    Y.pull Y o f A i (pullH c A i x) = pullH c A i (ψ.φ x) := by
  refine Y.complete.ext Y.tower (fun n => ?_)
  let s := r.pad (n + 1)
  let l := b.lift n r
  let g := c.units.comp (Y.tower.map n)
  have cut (x) : Y.tower.cut A i n (pullH c A i x) = g.hcell A i x := by
    rw [DMap.hcell_comp]; rfl
  let τ := (ModPower.mk p (n + 1)).comp σ
  have u : unitsMap (Sp.map (ModPower.mk p (n + 1))) ≫ unitsMap (Sp.map σ) =
      unitsMap (Sp.map τ) := by rw [← unitsMap_comp, ← Sp.map_comp]
  have h := Y.tower.coord Y.coord n
  have q := ψ.reduce_zp s (g.castBase u) h x
  rw [DMap.hcell_castBase, o.frob_eq s h (b.data n) _ l rfl] at q
  rw [cut_pull, cut, cut, q]
  · refine o.pull_eq_abs l (c.isBC_units.comp (Y.tower.bc n)) ?_
      (Y.map Y f n) rfl ?_ h A i x
    · rw [u]
      change unitsMap (Sp.map s.φ) ≫ unitsMap (Sp.map τ) = _
      rw [← unitsMap_comp, ← Sp.map_comp, PadicInt.ext_recNil s.nil (s.φ.comp τ) τ]
    · intro j
      change _ ≫ _ ≫ ((Y.tower.map n).app j).hom ≫ _ =
        _ ≫ _ ≫ ((Y.tower.map n).app j).hom ≫ _
      rw [model_hom_assoc]
      exact e j
  · rw [b.data_pd]
    exact MainPD.canon_compatible ..

end SpModel

/-! ### Singletons -/

namespace Vertex

abbrev point : Discrete Unit := ⟨()⟩

abbrev diag (X : SchFT R) : Discrete Unit ⥤ SchFT R := (Functor.const _).obj X

def cart {X : SchFT R} {Y : SchFT k} {f : Sp k ⟶ Sp R} (c : SFT.Cart f Y X) :
    SFT.CartNat f (diag Y) (diag X) where
  app _ := c
  comm _ := (Category.id_comp c.hom).trans (Category.comp_id _).symm

variable {X Y Z : SchFT R} {i j l : ℤ}

def map (f : X ⟶ Y) : DMap (Fam (diag X)) (Fam (diag Y)) (𝟙 _) :=
  .ofHom (Functor.whiskerRight ((Functor.const _).map f) (ofSFT (Sp R)))

lemma good (X : SchFT R) [h : Smooth X.π] [h' : IsProjective X.π] :
    Good (diag X) :=
  ⟨fun _ => h, fun _ => h'⟩

abbrev Hdiag (X : SchFT R) := H (diag X) (single point)
abbrev V (X : SchFT R) := ((Geo.N R).obj (.op X)).H

def cup (e : i + j = l) (x : V X i) (y : V X j) : V X l :=
  ((forms (ofSFT (Sp R))).obj X).cup.rg.H e x y

def iso (X : SchFT R) (i : ℤ) : Hdiag X i ≃ₗ[R] V X i :=
  let F := Fam (diag X)
  letI := drScalar F (scalars R)
  { Cx.isoH (cohSingleIso (DR F) point) i with
    map_smul' := (cohSingleIso_linear (DR F) R point).H_smul }

lemma iso_map (f : X ⟶ Y) (x : Hdiag Y i) :
    iso X i ((map f).hcell _ i x) =
      ((Geo.N R).map f.op).H i (iso Y i x) :=
  Cx.Hom.H_square (cohSingleIso_nat _ (map f).dr point) i x

lemma iso_cup (e : i + j = l) (x : Hdiag X i) (y : Hdiag X j) :
    iso X l (hcup _ e x y) = cup e (iso X i x) (iso X j y) :=
  (forms (Fam (diag X))).hsingle_hcup point e x y

lemma cup_iso (e : i + j = l) (x : V X i) (y : V X j) :
    (iso X l).symm (cup e x y) = hcup _ e ((iso X i).symm x) ((iso X j).symm y) := by
  apply (iso X l).injective
  simp only [iso_cup, LinearEquiv.apply_symm_apply]

variable [AdicSpec] [IsDomain R] [CharZero R] [IsNoetherianRing R]
  [IsAdicComplete (powerIdeal p R) R]
  (b : Red p R k)

abbrev special (X : SchFT R) : SchFT k := X.baseChange (Sp.map b.σ)

@[implicit_reducible]
def model (X : SchFT R) [Smooth X.π] [IsProjective X.π] : SpModel b (diag X) where
  coord := (good X).coord
  complete := AdicSpec.complete _ (good X)
  special := Fam (diag (special b X))
  ι := (cart (X.cart (Sp.map b.σ))).units
  bc := SFT.CartNat.isBC_units _

variable (o : Op)
  [Smooth X.π] [Smooth Y.π] [Smooth Z.π]
  [IsProjective X.π] [IsProjective Y.π] [IsProjective Z.π]

/-- Pullback by a special map (smooth projective schemes). -/
def pull (f : special b X ⟶ special b Y) (i) : V Y i →ₗ[R] V X i :=
  (iso X i).toLinearMap ∘ₗ
    (model b X).pull (model b Y) o (map f) (single point) i ∘ₗ
      (iso Y i).symm.toLinearMap

lemma pull_iso (f : special b X ⟶ special b Y) (x : Hdiag Y i) :
    pull b o f i (iso Y i x) =
      iso X i ((model b X).pull (model b Y) o (map f) (single point) i x) := by
  rw [pull, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

lemma pull_comp (f : special b X ⟶ special b Y) (g : special b Y ⟶ special b Z) (i) :
    pull b o (f ≫ g) i = pull b o f i ∘ₗ pull b o g i := by
  refine LinearMap.ext (fun x => ?_)
  obtain ⟨x, rfl⟩ := (iso Z i).surjective x
  rw [LinearMap.comp_apply, pull_iso, pull_iso, pull_iso,
    (model b X).pull_comp (model b Y) (model b Z) o (map f) (map g) (map (f ≫ g))
      (fun _ => toUnits_ext rfl)]

lemma pull_red (f : X ⟶ Y) (x : V Y i) :
    pull b o (f.baseChange (Sp.map b.σ)) i x = ((Geo.N R).map f.op).H i x := by
  obtain ⟨x, rfl⟩ := (iso Y i).surjective x
  rw [pull_iso, (model b X).pull_lift (model b Y) o (map (f.baseChange _)) (map f)
    (fun _ => toUnits_ext (SFT.comm_baseChange f (Sp.map b.σ))), iso_map]

lemma pull_cup (m : o.Multiplicative)
    (f : special b X ⟶ special b Y) (e : i + j = l) (x : V Y i) (y : V Y j) :
    pull b o f l (cup e x y) = cup e (pull b o f i x) (pull b o f j y) := by
  obtain ⟨x, rfl⟩ := (iso Y i).surjective x
  obtain ⟨y, rfl⟩ := (iso Y j).surjective y
  rw [← iso_cup, pull_iso, pull_iso, pull_iso, SpModel.pull_cup _ _ _ m, iso_cup]

lemma pull_prime (r : Power p R) {σ : ℤ_[p] →+* R}
    {Z : SchFT ℤ_[p]} (c : SFT.Cart (Sp.map σ) X Z)
    (f : special b X ⟶ special b X)
    (e : f.hom ≫ (X.cart (Sp.map b.σ)).hom ≫ c.hom =
      (special b X).X.frobenius p ((special b X).natCast_zero p b.zero) ≫
        (X.cart (Sp.map b.σ)).hom ≫ c.hom)
    (ψ : AbsPhi o (Power.zp p) (diag Z) (single point) i)
    (x : Hdiag Z i) :
    pull b o f i (iso X i (pullH (cart c) _ _ x)) =
      iso X i (pullH (cart c) _ _ (ψ.φ x)) := by
  rw [pull_iso, (model b X).pull_prime r (cart c) (map f)
    (fun _ => toUnits_ext e) ψ]

end Vertex
end Deep.Crys
end OAI.NumberTheory.Transcendence
