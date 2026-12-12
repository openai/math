module

public import OAI.NumberTheory.Vojta.Statements
public import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.FieldOfDefinition
public import OAI.NumberTheory.Vojta.Geometry.Counting.Discriminant
import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting

/-! # Passage for points and counting -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (heightCertificate AlgPoint ReductionModel)
open OAI.NumberTheory.Transcendence.Arith (FinPlace)

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ sp k}
variable {F : Type} [Field F] [Algebra k F]

def points : Pt π F ≃ AlgPoint π F where
  toFun x := ⟨⟨x.val⟩, x.property⟩
  invFun x := ⟨x.val.hom, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev schemePoint (x : Pt π F) := (points x).val

variable [NumberField k]

def field [IsProper π] (x : AlgPt π) : FieldOfDefinition x where
  F := (points x).field
  num := inferInstance
  finite := inferInstance
  desc := ⟨(points x).desc.hom, (points x).desc_over⟩
  extends_eq := congrArg Scheme.pt.hom (points x).map_desc
  minimal E y h := ((points x).defined_iff E).mp ⟨schemePoint y, Scheme.pt.ext h⟩

omit [NumberField k] in
lemma fieldOfDefinition_subsingleton (x : AlgPt π) : Subsingleton (FieldOfDefinition x) := by
  constructor
  rintro ⟨a, n, _, y, h, m⟩ ⟨b, n', _, y', h', m'⟩
  obtain rfl : a = b := le_antisymm (m _ _ h') (m' _ _ h)
  obtain rfl : y = y' := Subtype.ext (congrArg Scheme.pt.hom
    (Scheme.pt.map_field_injective a.val.toRingHom
      (Scheme.pt.ext (h.trans h'.symm)) : schemePoint y = schemePoint y'))
  rfl

def model (M : CountingModel π) : ReductionModel π :=
  ⟨M.S₀, M.Y, M.model, M.proper, M.j, M.genericFibre⟩

variable [NumberField F]

lemma good_iff (M : CountingModel π) (x : Pt π F) (w : FinPlace F) :
    Good M w ↔ w.comap (π.pt (schemePoint x)).toRingHom ∉ (model M).S := by
  rw [(points x).liesOver, Sp.toRingHom_pt]
  exact ⟨fun hg h => hg _ h rfl, fun h v hv e =>
    h ((IsDedekindDomain.HeightOneSpectrum.ext e :
      w.comap (algebraMap k F) = v).symm ▸ hv)⟩

lemma hit_iff (M : CountingModel π) (D : Set X) (x : Pt π F) (w : FinPlace F) :
    Hit M D x w ↔ (model M).contact D (schemePoint x) w :=
  and_congr (good_iff M x w)
    ⟨fun ⟨y, e, h⟩ => ⟨⟨y⟩, Scheme.pt.ext e, h⟩,
      fun ⟨y, e, h⟩ => ⟨y.hom, congrArg Scheme.pt.hom e, h⟩⟩

lemma count_eq (M : CountingModel π) (D : Set X) (x : Pt π F) :
    count M D x = (model M).count D (schemePoint x) := by
  classical
  unfold count Geometry.ReductionModel.count
  congr 1
  exact finsum_congr fun w => if_congr (hit_iff M D x w) rfl rfl

lemma reduces (M : CountingModel π) (x : Pt π F) : Reduces M x where
  reduction w hw := by
    obtain ⟨y, hy, h⟩ := (heightCertificate.extension (model M) ∅ (schemePoint x) w
      ((good_iff M x w).mp hw)).1
    exact ⟨y.hom, congrArg Scheme.pt.hom hy,
      fun z hz => congrArg Scheme.pt.hom (h ⟨z⟩ (Scheme.pt.ext hz))⟩
  finite D h hx := (heightCertificate.finite_contact (model M) h (schemePoint x) hx).subset
    fun w hw => (hit_iff M D x w).mp hw

lemma arithmeticOfWeil (π : X ⟶ sp k) [IsProper π] [IsIntegral X]
    (h : ∀ L, IsLine L → WeilFacts π L) :
    ArithmeticFacts π where
  pointField x := ⟨⟨field x⟩, fieldOfDefinition_subsingleton x⟩
  supp_desc x P := by
    rw [(fieldOfDefinition_subsingleton x).elim P (field x)]
    exact (points x).support_desc
  model S := by
    obtain ⟨M, e, f, i⟩ := heightCertificate.count_certificate.strict_model π S
    exact ⟨⟨M.S, M.Y, M.model, M.proper, M.j, M.pb⟩, e, i, f⟩
  reduces M _ _ _ _ x := reduces M x
  changeCount M N D h := by
    obtain ⟨c, hc⟩ := heightCertificate.change_count (model M) (model N) h
    exact ⟨c, by intros; rw [count_eq, count_eq]; apply hc; assumption⟩
  weil := h

end OAI.NumberTheory.Vojta.Comparison
