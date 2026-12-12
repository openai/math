module

public import OAI.NumberTheory.Transcendence.Geo.Log.Comparison

/-!
# Analytic log structures pulled from algebraic families

`Analyzed` allows any choice of the pulled log structure (so, for
instance, we can keep using our previous definitions for ordinary
forms). Ring sheaf of plotted holomorphic germs as before. Used
especially for good pairs.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

lemma DiffSpace.hom_ext_strict {A B C : DiffSpace} (i : B ⟶ C)
    (hi : i.arrow.toMap.log.IsStrict) (h : A.pl.log.IsLog)
    {f g : A ⟶ B} (e : f ≫ i = g ≫ i)
    (eb : f.arrow.base = g.arrow.base)
    (hr : ∀ s, f.arrow.toMap.ring.rawMap s = g.arrow.toMap.ring.rawMap s) :
    f = g :=
  hom_ext (PLRingSh.Arrow.raw_ext eb (PLRing.Hom.ext (RingHom.ext hr) (MonoidHom.ext
    (hi.raw_ext h f.arrow.toMap.log g.arrow.toMap.log eb hr (fun m =>
      congrArg (fun u => u.arrow.toMap.log.rawMap m) e)))))

namespace LogFam

open Analytic

variable {S : Scheme.{0}} {s : S.pt ℂ} {A B C : LogFam (.units S)}

abbrev anObj (A : LogFam (.units S)) (s : S.pt ℂ) := A.π.hom.anPlot s

def Map.anMap (f : A ⟶ B) (s : S.pt ℂ) : A.anObj s ⟶ B.anObj s :=
  f.hom.hom.anSqPlot (𝟙 S) f.w_hom (Scheme.pt.pt_id s)

lemma anMap_id : Map.anMap (𝟙 A) s = 𝟙 _ :=
  PlotCat.hom_ext fun x => Subtype.ext (Scheme.pt.pt_id x.1)

lemma anMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).anMap s = f.anMap s ≫ g.anMap s :=
  PlotCat.hom_ext fun x => Subtype.ext (Scheme.pt.pt_comp f.hom.hom g.hom.hom x.1)

/-- Choice of pulled log structure for analytification. -/
structure Analyzed (A : LogFam (.units S)) (s : S.pt ℂ) where
  log : PrelogSh (HolSheaf (A.anObj s))
  isLog : log.IsLog
  unit : A.log.Map log (A.π.hom.anHolMap s)
  strict : unit.IsStrict

@[implicit_reducible]
def analyzed (A : LogFam (.units S)) (s : S.pt ℂ) : A.Analyzed s where
  log := A.log.pull (A.π.hom.anHolMap s)
  isLog := A.log.pull_isLog _
  unit := A.log.pullMap _
  strict := A.log.pullMap_strict _

namespace Analyzed

variable (a : A.Analyzed s) (b : B.Analyzed s) (c : C.Analyzed s)

@[implicit_reducible]
def space : DiffSpace := .hol a.log

def scalar : a.space.Scalar ℂ := DiffSpace.holScalar _

def comparison : a.space ⟶ A.space := (A.anHolMap_isOverPoint s).space a.unit

lemma comparison_scalar {K : Type} [CommRing K] (α : K →+* S.𝒪.Sections) (σ : K →+* ℂ)
    (h : ∀ r, s.eval (fun x => α r x ()) = σ r) :
    (A.spaceScalar α).Maps a.scalar σ a.comparison :=
  (A.anHolMap_isOverPoint s).scalar a.unit _ _ h

def logMap (f : A ⟶ B) : b.log.Map a.log (f.anMap s).mapHol :=
  b.strict.descOf a.isLog _ (a.unit.comp f.hom.log)
    (TopSite.geom_ext fun x => (Scheme.pt.support_pt f.hom.hom x.1).symm)
    (f.hom.hom.anHolMap_naturality (𝟙 S) f.w_hom (Scheme.pt.pt_id s))

lemma logMap_unit (f : A ⟶ B) (m : B.log.Raw) :
    (a.logMap b f).rawMap (b.unit.rawMap m) = a.unit.rawMap (f.hom.log.rawMap m) := by
  erw [logMap, PrelogSh.Map.IsStrict.descOf_rawMap]; rfl

def map (f : A ⟶ B) : a.space ⟶ b.space :=
  DiffSpace.holMap (f.anMap s).mapHol_isHol (a.logMap b f)

lemma map_scalar (f : A ⟶ B) :
    b.scalar.Maps a.scalar (RingHom.id ℂ) (a.map b f) :=
  DiffSpace.holMap_scalar (f.anMap s).mapHol_isHol _

lemma naturality (f : A ⟶ B) :
    a.map b f ≫ b.comparison = a.comparison ≫ f.space :=
  DiffSpace.hom_ext <| PLRingSh.Arrow.raw_ext
    (TopSite.geom_ext fun x => Scheme.pt.support_pt f.hom.hom x.1)
    (PLRing.Hom.ext
      (RingHom.ext (f.hom.hom.anHolMap_naturality (𝟙 S) f.w_hom (Scheme.pt.pt_id s)))
      (MonoidHom.ext (a.logMap_unit b f)))

lemma map_strict (f : A ⟶ B) (hf : f.hom.IsStrict) :
    (a.logMap b f).IsStrict := by
  refine .of_comp ?_ b.strict
  change (a.map b f ≫ b.comparison).arrow.toMap.log.IsStrict
  rw [naturality]
  exact a.strict.comp hf

lemma map_id : a.map a (𝟙 A) = 𝟙 _ := by
  apply DiffSpace.hom_ext_strict a.comparison a.strict a.isLog
  · rw [naturality, Map.space_id, Category.id_comp, Category.comp_id]
  · change PlotCat.holSites.map (Map.anMap (𝟙 A) s) = _
    rw [anMap_id, PlotCat.holSites.map_id]; rfl
  · intro u
    change (Map.anMap (𝟙 A) s).mapHol.rawMap u = u
    rw [anMap_id]
    exact funext fun x => HolOs.pull_id (u x)

lemma map_comp (f : A ⟶ B) (g : B ⟶ C) :
    a.map c (f ≫ g) = a.map b f ≫ b.map c g := by
  apply DiffSpace.hom_ext_strict c.comparison c.strict a.isLog
  · have e : (f ≫ g).space = f.space ≫ g.space :=
      (Map.space_congr rfl).trans (f.space_comp g)
    rw [naturality, Category.assoc, naturality, ← Category.assoc, naturality,
      e, Category.assoc]
  · change PlotCat.holSites.map ((f ≫ g).anMap s) = _
    rw [anMap_comp, PlotCat.holSites.map_comp]; rfl
  · intro u
    change ((f ≫ g).anMap s).mapHol.rawMap u = _
    rw [anMap_comp]
    exact funext fun x => HolOs.pull_comp _ ((f.anMap s).regAt x) _ ((g.anMap s).regAt _) (u _)

instance (f : A ⟶ B) [IsIso f] : IsIso (a.map b f) :=
  ⟨b.map a (inv f),
    by rw [← map_comp, IsIso.hom_inv_id, map_id],
    by rw [← map_comp, IsIso.inv_hom_id, map_id]⟩

/-! ## Trivial log -/

@[implicit_reducible]
def ordinary (X : SFT S) (s : S.pt ℂ) : ((ofSFT S).obj X).Analyzed s where
  log := holLog (X.π.anPlot s)
  isLog := PrelogSh.units_isLog _
  unit := PrelogSh.unitsMap (X.π.anHolMap s)
  strict := PrelogSh.unitsMap_strict _

lemma ordinary_space (X : SFT S) (s : S.pt ℂ) :
    (ordinary X s).space = (X.π.anPlot s).holSpace := rfl

lemma ordinary_scalar (X : SFT S) (s : S.pt ℂ) :
    (ordinary X s).scalar = (X.π.anPlot s).holScalar := rfl

lemma ordinary_comparison (X : SFT S) (s : S.pt ℂ) :
    (ordinary X s).comparison = Geo.compareMap s X := rfl

lemma ordinary_map {X Y : SFT S} (f : X ⟶ Y) :
    (ordinary X s).map (ordinary Y s) ((ofSFT S).map f) =
      ((SFT.anPlotFunctor s).map f).holSpace :=
  DiffSpace.hom_ext (PLRingSh.Arrow.ext_inj (PrelogSh.units_injective _) rfl (fun _ => rfl))

end Analyzed
end LogFam
end OAI.NumberTheory.Transcendence
