module

public import OAI.NumberTheory.Langlands.Price.Factor
public import OAI.NumberTheory.Langlands.DG.DMap.DMap
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.MassBasic

/-! # Factors and shows -/

public section

namespace OAI.NumberTheory.Langlands.Price.Factor
open DG CategoryTheory CategoryTheory.Limits

section
variable {C D : TriCat.{0}} {P : Price C} {Q : Price D}
    {r : ℝ} {f g : C → D}

lemma iso (h : P.Factor Q f r) (e : ∀ x, f x ≅ g x) : P.Factor Q g r where
  nonneg := h.nonneg
  charge x := (Q.Z_iso (e x).symm).trans (h.charge x)
  mass x := (Q.mass_iso (e x).symm).trans (h.mass x)
  high k := Q.high_iso (h.high k) (e _)
  low k := Q.low_iso (h.low k) (e _)

lemma zero : P.Factor Q f 0 ↔ ∀ x, IsZero (f x) := by
  constructor
  · intro h x
    rw [← Q.mass_eq_zero_iff,h.mass,zero_mul]
  · exact fun h => ⟨le_rfl,fun x => by rw [Q.Z_zero (h x),Complex.ofReal_zero,zero_mul],
      fun x => by rw [Q.mass_of_isZero (h x),zero_mul],
      fun _ => Q.high_zero _ (h _),fun _ => Q.low_zero _ (h _)⟩
end

variable {C D : DGCat.{0}} [Stable C] [Stable D]
    {P : Price C.triCat} {Q : Price D.triCat} {r : ℝ} {F : C ⟶ D}

lemma of_shows (h : F.Shows P Q r) : P.Factor Q F.obj r :=
  ⟨h.pos.le,h.charge,h.mass,@h.high,@h.low⟩

lemma shows (h : P.Factor Q F.obj r) (k : 0 < r) : F.Shows P Q r :=
  ⟨k,h.charge,@h.high,@h.low⟩

lemma mk_shows {f : Enh C D} (h : P.Factor Q f.ob r) (k : 0 < r) :
    (DMap.mk f).Shows P Q r :=
  shows (h.iso (DMap.hMk f).symm.app) k

lemma of_mk {f : Enh C D} (h : (DMap.mk f).Shows P Q r) :
    P.Factor Q f.ob r :=
  (of_shows h).iso (DMap.hMk f).app

end OAI.NumberTheory.Langlands.Price.Factor
