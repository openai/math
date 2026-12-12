module

public import OAI.NumberTheory.Transcendence.Geo.Log.Divisors
public import OAI.NumberTheory.Transcendence.Geo.Ncf.Defs
public import OAI.NumberTheory.Transcendence.Deep.Frob.Units

/-!
# Log families of normal crossings degenerations

* `Ncf.log`: map of divisor log schemes
* `NcfDiagram.log`: diagram of families
* `NcfDiagram.logMatch`: log pullback for label-matching cartesian squares
* `NcfDiagram.logOrd`: log pullback for cartesian squares landing off the divisor

Strictness of `logMatch` will be proved separately.
-/

@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence LogSch LogFam

namespace AlgebraicGeometry

open Scheme.IdealSheafData

variable {T S : Scheme.{0}} {ι : Type} [Fintype ι]
variable {s : S ⟶ T} {D : S.IdealSheafData} {m : ι → ℕ}

namespace Ncf

variable {X : Scheme.{0}} {f : X ⟶ S} {V : ι → X.IdealSheafData}
variable (h : Ncf s D m f V)

/-- Log family structural morphism. -/
def log : ofDivisors V ⟶ ofOne D :=
  ofDivisorsMap f fun _ => by
    rw [h.divisor]
    exact prod_mem fun i _ => pow_mem (mem_monomials V i) _

@[simp] lemma log_hom : h.log.hom = f := rfl

@[implicit_reducible]
def logFam : LogFam (ofOne D) :=
  ⟨ofDivisors V, h.log⟩

include h

lemma ordinary_iff (x : X) :
    f x ∉ D.support ↔ ∀ i, x ∉ (V i).support := by
  have e : f x ∉ D.support ↔ x ∉ (D.comap f).support := by rw [support_comap]; rfl
  rw [e, h.divisor]
  simp only [mem_support_iff_stalk_ne_top, not_not, stalk_prod, stalk_pow,
    ← Ideal.isUnit_iff, IsUnit.prod_univ_iff]
  exact forall_congr' fun i => isUnit_pow_iff (h.shape.pos i).ne'

lemma trivialAt {x : X} (hx : f x ∉ D.support) : (ofDivisors V).TrivialAt x :=
  trivialAt_ofDivisors V ((h.ordinary_iff x).mp hx)

end Ncf

namespace NcfDiagram

variable {J : Type*} [Category* J] {F : J ⥤ SFT S}
variable {V : ∀ j, ι → (F.obj j).X.IdealSheafData}
variable (h : NcfDiagram s D m F V)

/-- Log family diagram. -/
@[implicit_reducible]
def log : J ⥤ LogFam (ofOne D) where
  obj j := (h.ncf j).logFam
  map a := homMk (ofDivisorsMatch (F.map a).hom (h.comap a))
    (ofDivisors_ext (F.map a).over)
  map_id j := hom_ext (ofDivisors_ext (congrArg SFT.Hom.hom (F.map_id j)))
  map_comp a b := hom_ext (ofDivisors_ext (congrArg SFT.Hom.hom (F.map_comp a b)))

@[simp] lemma log_total (j : J) : (h.log.obj j).total = ofDivisors (V j) := rfl
@[simp] lemma log_π (j : J) : (h.log.obj j).π = (h.ncf j).log := rfl
@[simp] lemma log_map_hom {j k : J} (a : j ⟶ k) :
    (h.log.map a).hom.hom = (F.map a).hom := rfl

lemma log_underlying : DMap.underlying h.log = F ⋙ SFT.forget S := rfl

variable {T' S' : Scheme.{0}} {s' : S' ⟶ T'} {D' : S'.IdealSheafData}
variable {m' : ι → ℕ} {F' : J ⥤ SFT S'} {V' : ∀ j, ι → (F'.obj j).X.IdealSheafData}

section Match

variable (h' : NcfDiagram s' D' m' F' V')
variable {u : S' ⟶ S} (a : SFT.CartNat u F' F)
variable (ed : D.comap u = D')
variable (ev : ∀ j i, (V j i).comap (a.app j).hom = V' j i)

/-- Pullback matching labels. -/
def logMatch : DMap h'.log h.log (ofOneMatch u ed) where
  app j := ⟨ofDivisorsMatch (a.app j).hom (ev j), ofDivisors_ext (a.app j).over⟩
  naturality b := ofDivisors_ext (a.naturality b)

@[simp] lemma logMatch_app_hom (j : J) :
    ((h.logMatch h' a ed ev).app j).hom.hom = (a.app j).hom := rfl

end Match

section Ordinary

variable {u : S' ⟶ S} (a : SFT.CartNat u F' F) (ho : ∀ x, u x ∉ D.support)

/-- Pullback over the ordinary locus. -/
def logOrd : DMap (F' ⋙ ofSFT S') h.log (ofOneOrd u ho) where
  app j := ⟨fromUnits _ (a.app j).hom (fun x => (h.ncf j).trivialAt (by
    rw [← Scheme.Hom.comp_apply, (a.app j).over]; exact ho _)),
    fromUnits_ext (a.app j).over⟩
  naturality b := fromUnits_ext (a.naturality b)

@[simp] lemma logOrd_app_hom (j : J) :
    ((h.logOrd a ho).app j).hom.hom = (a.app j).hom := rfl

lemma logOrd_isBC : (h.logOrd a ho).IsBC :=
  ⟨strict_from_units _, fun j => ⟨strict_from_units _, strict_from_units _, (a.app j).pb⟩⟩

end Ordinary

end NcfDiagram
end AlgebraicGeometry
