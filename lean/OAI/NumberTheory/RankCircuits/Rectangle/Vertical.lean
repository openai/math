/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Scalar
public import OAI.NumberTheory.RankCircuits.Rectangle.ColdPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Plates
open Params
variable {plain : Bool} (z : Plates plain)

variable [ColdPage z]

theorem br_zero {s} (hs : z.Live s) : z.br s 0 = 0 := by
  have h₀ : z.CheapB 0 := by trop
  have h := z.br_add hs h₀ h₀
  rw [show (0:z.branch)+0 = 0 by standardize; simp] at h
  exact add_left_cancel ((h.symm).trans (add_zero _).symm)

theorem br_neg {s A} (hs : z.Live s) (hA : z.CheapB A) :
    z.br s (-A) = -(z.br s A) := by
  rw [eq_neg_iff_add_eq_zero, ← z.br_add hs hA.neg hA,
    show -A+A = 0 by standardize; simp, z.br_zero hs]

theorem ver_zero {s} (hs : z.Live s) : z.ver s 0 = 0 := by
  rw [ver, vert_zero, z.br_zero hs]

theorem ver_one {s} (hs : z.Live s) : z.ver s 1 = Hom.id _ := by
  rw [ver, vert_one, z.br_one hs]

theorem ver_mul {s A B} (hs : z.Live s) (hA : z.Cheap A) (hB : z.Cheap B) :
    z.ver s (A*B) = (z.ver s A).comp (z.ver s B) := by
  rw [ver, vert_mul]; exact z.br_mul hs (by simpa) (by simpa)

theorem ver_add {s A B} (hs : z.Live s) (hA : z.Cheap A) (hB : z.Cheap B) :
    z.ver s (A+B) = z.ver s A + z.ver s B := by
  rw [ver, vert_add]; exact z.br_add hs (by simpa) (by simpa)

theorem ver_neg {s A} (hs : z.Live s) (hA : z.Cheap A) :
    z.ver s (-A) = -(z.ver s A) := by
  rw [ver, vert_neg]; exact z.br_neg hs (by simpa)

theorem ver_full {s A} (hs : z.Live s) (hA : z.Cheap A) (hf : z.Full A) :
    (z.ver s A).Bijective :=
  z.br_full hs (by simpa) (fun σ => by simpa)

theorem rad_ver {s A} (hs : z.Live s) (hA : z.Cheap A) (a) :
    (z.rad s a).comp (z.ver s A) = (z.ver s A).comp (z.rad s a) :=
  z.rad_br hs (by simpa) _

theorem res_ver {s t A} (hs : z.Live s) (ht : t ≤ s) (hA : z.Cheap A) :
    (z.res s t).comp (z.ver s A) = (z.ver t A).comp (z.res s t) :=
  z.res_br hs ht (by simpa)

theorem br_smul {s b A} (hs : z.Live s)
    (hb : z.Cheap (z.scalar b)) (hA : z.CheapB A) :
    z.br s (b • A) = (z.ver s (z.scalar b)).comp (z.br s A) := by
  rw [← vert_scalar_mul]
  exact z.br_mul hs (by simpa) hA

theorem ver_smul {s b A} (hs : z.Live s)
    (hb : z.Cheap (z.scalar b)) (hA : z.Cheap A) :
    z.ver s (b • A) = (z.ver s (z.scalar b)).comp (z.ver s A) := by
  rw [← scalar_mul_matrix]
  exact z.ver_mul hs hb hA

theorem br_scalar_comm {s b A} (hs : z.Live s)
    (hb : z.Cheap (z.scalar b)) (hA : z.CheapB A) :
    (z.br s A).comp (z.ver s (z.scalar b)) = (z.ver s (z.scalar b)).comp (z.br s A) := by
  have h : z.CheapB (z.vert (z.scalar b)) := by simpa
  rw [ver, ← z.br_mul hs hA h, ← z.br_mul hs h hA, scalar_commB]

theorem ver_scalar_comm {s b A} (hs : z.Live s)
    (hb : z.Cheap (z.scalar b)) (hA : z.Cheap A) :
    (z.ver s A).comp (z.ver s (z.scalar b)) = (z.ver s (z.scalar b)).comp (z.ver s A) :=
  z.br_scalar_comm hs hb (by simpa)

theorem ver_scalar_bijective {s b} (hs : z.Live s)
    (hb : z.Cheap (z.scalar b)) (h : b ≠ 0) : (z.ver s (z.scalar b)).Bijective :=
  z.ver_full hs hb (z.full_scalar h)

end Plates
end OAI.NumberTheory.RankCircuits.Square
