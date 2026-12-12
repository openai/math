module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Monomial
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Cotangent
import OAI.NumberTheory.Transcendence.Geo.Log.SNCBundle
import OAI.NumberTheory.Transcendence.Geo.QC.Finite

/-! # Log cotangent bundle on an SNC pair -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry.logCotangent

open LogSch

variable {X Y S : Scheme.{0}} {x : X} {f : X ⟶ S} {D : Set X}

abbrev family (f : X ⟶ S) (D : Set X) : LogFam (units S) :=
  ⟨_, (divisorial X Dᶜ).toUnits f⟩

abbrev MonoidAt (D : Set X) (x : X) := (boundaryStalk D x).M

abbrev α (D : Set X) (x : X) : MonoidAt D x →* X.Os x :=
  (boundaryStalk D x).α

section

variable (f D)

def dx (f : X ⟶ S) (D : Set X) (x : X) : X.Os x →+ logCotangent f D x :=
  ((family f D).diff.stalk x).dx

def dlog (f : X ⟶ S) (D : Set X) (x : X) : MonoidAt D x → logCotangent f D x :=
  ((family f D).diff.stalk x).dlog

lemma dx_α (m : MonoidAt D x) : dx f D x (α D x m) = α D x m • dlog f D x m :=
  ((family f D).diff.stalk x).dx_α m

lemma regAt_dlog {m : (boundaryLog D).Raw} (h : (boundaryLog D).RegAt x m) :
    (logCotangent f D).RegAt x (fun y => dlog f D y (m y)) :=
  (family f D).diff.map_dlog.regAt h

abbrev familyForget (f : X ⟶ S) (D : Set X) :
    (family f D).Map (cotangent.family f) (𝟙 _) :=
  ⟨(divisorial X Dᶜ).toUnits (𝟙 X), toUnits_ext ((Category.id_comp f).trans
    (Category.comp_id _).symm)⟩

def inclusion (f : X ⟶ S) (D : Set X) :
    ModSh.Map (Scheme.Hom.map𝒪 (𝟙 X)) (cotangent f) (logCotangent f D) :=
  (familyForget f D).allows.omegaMap

lemma inclusion_dx (x : X) (a : X.Os x) :
    (inclusion f D).stalkOs x (cotangent.dx f x a) = dx f D x a :=
  (((familyForget f D).allows x).omegaMap_dx a).trans <|
    congrArg (dx f D x) (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) a)

end

section

variable {p : Y ⟶ X} {g : Y ⟶ S} {E : Set Y}

abbrev familyMap (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) :
    (family g E).Map (family f D) (𝟙 _) :=
  ⟨divisorialMap p s, toUnits_ext (w.trans (Category.comp_id _).symm)⟩

def mapOver (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) :
    ModSh.Map p.map𝒪 (logCotangent f D) (logCotangent g E) :=
  (familyMap w s).allows.omegaMap

lemma mapOver_dx (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) (a : X.Os (p y)) :
    (mapOver w s).stalkOs y (dx f D (p y) a) = dx g E y (p.mapOs y a) :=
  ((familyMap w s).allows y).omegaMap_dx a

end

variable {k : Type} [Field k] {π : X ⟶ Sp k} {ι : Type} [Fintype ι] {z : ι → X.Os x}

lemma exists_log_raw (h : NC π D) (c : IsLogChart π D x z) :
    ∃ m : ι → (boundaryLog D).Raw, (∀ i, (boundaryLog D).RegAt x (m i)) ∧
      (fun i => α D x (m i x)) = z := by
  obtain ⟨l, _, e⟩ := c.freeGenerators h
  choose m hm he using fun i => (boundaryLog D).exists_regAt (l i)
  exact ⟨m, hm, funext fun i => (congrArg (α D x) (he i)).trans (e i)⟩

lemma exists_basis (h : NC π D) (m : ι → MonoidAt D x)
    (c : IsLogChart π D x (α D x ∘ m)) :
    ∃ b : Module.Basis ι (X.Os x) (logCotangent π D x), ∀ i, b i = dlog π D x (m i) := by
  obtain ⟨l, hl, e⟩ := c.freeGenerators h
  obtain rfl : l = m := funext fun i => Subtype.ext (e i)
  let f := Equiv.sumEmpty ι Empty
  have hz : π.Chart x (Sum.elim (α D x ∘ l) (Empty.elim)) := by
    convert c.chart.reindex f using 1
    funext i
    cases i with
    | inl => rfl
    | inr i => cases i
  let b := (family π D).freeBasis (trivialAt_units _ _) hl hz
  exact ⟨b.reindex f, fun i =>
    (Module.Basis.reindex_apply b f i).trans
      ((family π D).freeBasis_apply (trivialAt_units _ _) hl hz _)⟩

lemma vb {n : ℕ} (h : SNC π D) (hn : ∀ x, π.rdim x = n) :
    (logCotangent π D).VBOfRank n := by
  intro x
  obtain ⟨z, c⟩ := h.exists_logChart x (hn x)
  obtain ⟨m, hm, rfl⟩ := exists_log_raw h.nc c
  refine ModSh.freeAt_iff_basis.mpr ⟨_, fun i => regAt_dlog π D (hm i), ?_⟩
  filter_upwards [c.eventually (fun i y => α D y (m i y))
    (fun i => X.regAt_𝒪.mp (PrelogSh.raw_regAt (hm i))) h.nc.isCartier] with y hy
  exact exists_basis h.nc (fun i => m i y) hy

end OAI.NumberTheory.Vojta.Geometry.logCotangent
