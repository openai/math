module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Seed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraMixed
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Edge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Upper

/-!
# Rectangles have finite scalar energy
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


lemma scalar_mode (h : ∀ x y, L.raw x = L.raw y)
    (i : Mode L) : i = .scalar := by
  by_contra e
  have a (x) : i.e x = i.peak := (i.e.same (h x 1)).trans i.e_one
  have z := i.mean_zero e
  rw [Frame.mean_def] at z
  simp [a] at z
  exact i.peak_pos.ne' z

universe v
def dull (L : Lab.{v}) : Lab where
  G := L.G
  H := PUnit
  A := ⊤
  q := 1
  onto := fun _ => ⟨1,rfl⟩

lemma dull_eq (x y) : (dull L).raw x = (dull L).raw y := by
  let A := (dull L).A
  have t (x : (dull L).G) : x ∈ A := trivial
  exact ((dull L).raw_coe ⟨x,t x⟩).trans (((dull L).raw_coe ⟨y,t y⟩).symm)

lemma dull_reads {F : TimeGroup L.G → ℝ} (h : Reads (dull L).label F) :
    Reads L.label F := fun _ _ _ _ => h _ _ _ (Subtype.ext (dull_eq ..))

def monoOxide (s : Oxide L) : Oxide (dull L) where
  E := s.E
  S := s.S
  Λ := s.Λ
  laws := s.laws
  finite := s.finite
  mixed := ⟨s.mixed.left,s.mixed.right,
    fun a b c d e f g h k => s.mixed.inequality a (dull_reads b) c d (dull_reads e) f g (dull_reads h) k⟩

public lemma cap_corona (s : Corona L) : HasEnergyCap s.E := by
  intro u hu
  let F : Score L := chord (edge (1/2) u) Mode.scalar.e
  have he : pale F = fun z => (Icc 0 u).indicator
      (fun x => Real.exp (x/2)) z.1.toAdd := by
    funext
    rw [pale_white,pulse]
    simp_rw [one_div_mul_eq_div]
  rw [← he]
  have hf : Sunny F := fun _ => mul_nonneg (sunny_edge ..) zero_le_one
  refine lt_of_le_of_lt (s.upper hf) ?_
  rw [s.Q_scalar, lt_top_iff_ne_top, s.tariff_iff]
  exact s.integrable_scalar (by norm_num) hu

public theorem Oxide.cap (s : Oxide L) [Primer] : HasEnergyCap s.E := by
  obtain ⟨k,h⟩ := (monoOxide s).corona
    (fun i hi => (hi (scalar_mode dull_eq i)).elim)
  have hc := cap_corona k
  rw [h] at hc
  exact hc

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
