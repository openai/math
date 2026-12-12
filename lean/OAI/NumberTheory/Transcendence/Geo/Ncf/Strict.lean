module

public import OAI.NumberTheory.Transcendence.Geo.Ncf.Log
public import OAI.NumberTheory.Transcendence.Geo.Log.SNCDivisors

/-! # Monomial equation on log charts and strict base change -/

public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence LogSch LogFam

namespace AlgebraicGeometry

open Scheme.IdealSheafData

variable {T S : Scheme.{0}} {ι : Type} [Fintype ι]
variable {s : S ⟶ T} {D : S.IdealSheafData} {m : ι → ℕ}

namespace Ncf

variable {X : Scheme.{0}} {f : X ⟶ S} {V : ι → X.IdealSheafData}

open Scheme.Hom

lemma log_monomial (h : Ncf s D m f V) (x : X)
    (t : (ofOne D).M (f x)) (ht : D.stalk (f x) = Ideal.span {(ofOne D).α (f x) t})
    {κ : Type*} [Fintype κ] {r : κ → ι} (hr : Function.Injective r)
    (ha : ∀ i, x ∈ (V i).support → i ∈ Set.range r)
    (z : κ → (ofDivisors V).M x)
    (hz : ∀ j, (V (r j)).stalk x = Ideal.span {(ofDivisors V).α x (z j)}) :
    ∃ u, h.log.map x t =
      ((ofDivisors V).isLog x).unit u * ∏ j, z j ^ m (r j) := by
  apply ofDivisors_unit_mul
  trans (D.comap f).stalk x
  · rw [stalk_comap, ht, Ideal.map_span, Set.image_singleton]
    rfl
  rw [h.divisor, stalk_prod, map_prod, ← Ideal.prod_span_singleton]
  symm
  refine Fintype.prod_of_injective _ hr _ _ (fun i hi => ?_) (fun j => ?_)
  · have := mt (ha i) hi
    rw [mem_support_iff_stalk_ne_top, not_ne_iff] at this
    rw [stalk_pow, this]
    simp
  · rw [map_pow, stalk_pow, hz, Ideal.span_singleton_pow]

end Ncf

namespace NcfDiagram

variable {J : Type*} [Category* J] {F : J ⥤ SFT S}
variable {V : ∀ j, ι → (F.obj j).X.IdealSheafData}
variable (h : NcfDiagram s D m F V)

lemma log_map_strict {j k : J} (a : j ⟶ k) : (h.log.map a).hom.IsStrict :=
  ofDivisorsMatch_strict (h.ncf j).snc (h.ncf k).snc _ (h.comap a)

variable {T' S' : Scheme.{0}} {s' : S' ⟶ T'} {D' : S'.IdealSheafData}
variable {m' : ι → ℕ} {F' : J ⥤ SFT S'} {V' : ∀ j, ι → (F'.obj j).X.IdealSheafData}

lemma logMatch_isBC (h' : NcfDiagram s' D' m' F' V')
    {u : S' ⟶ S} (a : SFT.CartNat u F' F) (ed : D.comap u = D')
    (ev : ∀ j i, (V j i).comap (a.app j).hom = V' j i) :
    (h.logMatch h' a ed ev).IsBC :=
  have hb := ofDivisorsMatch_strict h'.shape.base.snc h.shape.base.snc u (fun _ => ed)
  ⟨hb, fun j => ⟨ofDivisorsMatch_strict (h'.ncf j).snc (h.ncf j).snc _ (ev j), hb, (a.app j).pb⟩⟩

end NcfDiagram
end AlgebraicGeometry
