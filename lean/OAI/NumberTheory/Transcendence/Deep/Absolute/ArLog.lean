module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArCenter
public import OAI.NumberTheory.Transcendence.Deep.Absolute.ValBase

/-!
# The divisorial log on arithmetic pairs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open AlgebraicGeometry CategoryTheory

variable {H B k : Type} [CommRing H] [CommRing B] [Field k] {ι : B →+* k}

namespace arSpace

@[implicit_reducible]
def valBase (ι : B →+* k) (σ : H →+* B) : ValBase (arSpace ι) H :=
  ValBase.mk (fun _ => Sp.map σ) (fun _ => Category.id_comp _)

lemma valBase_π (ι : B →+* k) (σ : H →+* B) (X) : (valBase ι σ).π X = Sp.map σ := rfl

lemma valBase_comp {Z : Type} [CommRing Z] (ι : B →+* k) (σ : H →+* B) (τ : Z →+* H) :
    valBase ι (σ.comp τ) = (valBase ι σ).pre τ :=
  ValBase.ext fun _ => Sp.map_comp _ _

end arSpace

namespace ArPair
variable {P Q : ArPair ι}

lemma mapsTo (f : P ⟶ Q) : Set.MapsTo f.right.hom (Set.range P.j) (Set.range Q.j) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, congrArg (fun g => g x) f.comm⟩

abbrev log (P : ArPair ι) := LogSch.divisorial P.Y.X (Set.range P.j)

lemma log_injective (P : ArPair ι) : P.log.log.Injective :=
  LogSch.divisorial_injective _ _

lemma log_trivialAt (P : ArPair ι) (x : P.X.X) : P.log.TrivialAt (P.j x) :=
  LogSch.trivialAt_divisorial _ ⟨x,rfl⟩

@[implicit_reducible]
def models (ι : B →+* k) : ArPair ι ⥤ LogSch where
  obj := log
  map f := LogSch.divisorialMap f.right.hom (mapsTo f)
  map_id _ := LogSch.fromDivisorial_ext rfl
  map_comp _ _ := LogSch.fromDivisorial_ext rfl

lemma models_obj (P : ArPair ι) : (models ι).obj P = P.log := rfl

lemma models_hom (f : P ⟶ Q) : ((models ι).map f).hom = f.right.hom := rfl

def logCenters (ι : B →+* k) :
    LogCenters (left ι ⋙ arSpace ι) .small (models ι) where
  toCenters := centers ι
  trivialAt := log_trivialAt

lemma logCenters_inc (P : ArPair ι) : (logCenters ι).inc P = P.j := rfl

def chart (ι : B →+* k) (σ : H →+* B) :
    LogSch.DChart (Prelog.units H).bundle (models ι) where
  app P := ((models ι).obj P).fromSp (P.Y.π ≫ Sp.map σ)
  naturality {P Q} f := by
    change PLRingSh.Chart.pull _ ((models ι).map f) = _
    exact LogSch.fromSp_ext H (by
      rw [PLRingSh.Chart.geom_pull, LogSch.fromSp_geom, LogSch.fromSp_geom]
      exact f.right.over_assoc (Sp.map σ))

lemma chart_geom (σ : H →+* B) (P : ArPair ι) :
    ((chart ι σ).app P).geom = P.Y.π ≫ Sp.map σ := LogSch.fromSp_geom ..

lemma center_chart (ι : B →+* k) (σ : H →+* B) :
    (chart ι σ).post (logCenters ι).pl = (arSpace.valBase ι σ).chart.reindex (left ι) :=
  (logCenters ι).post_chart ((arSpace.valBase ι σ).reindex (left ι)) (chart ι σ) fun P => by
    rw [chart_geom]
    exact (Category.assoc ..).symm.trans (congrArg (· ≫ Sp.map σ) P.comm)

end ArPair
end OAI.NumberTheory.Transcendence.Deep
