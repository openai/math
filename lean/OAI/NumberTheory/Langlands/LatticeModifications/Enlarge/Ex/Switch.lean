module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Payment
public import OAI.NumberTheory.Langlands.LatticeModifications.Royal
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
import OAI.NumberTheory.Langlands.LatticeModifications.TenderLinear

/-!
# Switching between ordinary-minus-off payments and correction payments
Uses `Draw`, `BP.Valid.FaceValue` and BP.Origin ideas/calculations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
open Lab XP DG

section
variable {ι κ : Type} [Finite ι] {L : Lab ι} {M : Lab κ} {G : Graph}
  {p : Route ι κ} {D : Venue L} {P : Venue M}
  {x : G.Rep D.C.Obj} {y : G.Rep P.C.Obj} [BookLaw]

private theorem subtract {B : Venue.Writer κ} {k q}
    (h : Payment p D P x y B k q)
    (u : D.Staffed) (v : P.License L p) (a : Venue.Writer ι) :
    ∃ k', Payment p D P x y (Venue.promote p a - B) k' (D.draw a - q) := by
  obtain ⟨r,t,e,i,rfl⟩ := h.ticket
  have plus := v.draw_through a
  have minus := h.bound.through h.charge
  have total := plus.sub minus
  obtain ⟨k,b⟩ := total.bound
  refine ⟨k,total.isCharge,b,r,t,e,i,?_⟩
  have read : t.collect r (P.late L p (P.draw (Venue.promote p a))) = D.draw a := by
    rw [v.late_draw]
    have f := Venue.Leg.of_shows u v.staffed e
    funext X
    have w := f.writer u v.staffed.here a X
    rw [Venue.promote_id] at w
    exact (inv_smul_eq_iff₀ f.pos.ne').mpr w
  rw [← read, ← map_sub]
  apply congrArg (t.collect r)
  have late := v.late_add plus (minus.smul (-1))
  rw [v.late_smul minus] at late
  simp only [neg_one_smul, ← sub_eq_add_neg] at late
  exact late

end

open Regalia
variable {ι σ : Type} [Finite σ] {L : Lab σ} {M : Lab (Option σ)} {G : Graph}
    {D : Venue L} {P : Venue M} {x : G.Rep D.C.Obj} {y : G.Rep P.C.Obj}
    (R : Regalia ι) (w : ι → σ → ℝ)

def offWriter : Venue.Writer (Option σ) :=
  writer (R.normal (fun i => op (duo (w i) 0)) (op (duo 0 (-1))))

theorem viaOff [BookLaw]
    (u : D.Staffed) (v : P.License L (railPath σ)) (q) :
    (∃ k, Payment (railPath σ) D P x y (offWriter R w) k q) ↔
    (∃ k, Payment (railPath σ) D P x y
      (R.correction (fun i => duo (w i) 0) (duo 0 (-1))) k (D.draw (R.width w) - q)) := by
  have eq : R.correction (fun i => duo (w i) 0) (duo 0 (-1)) =
      Venue.promote (railPath σ) (R.width w) - offWriter R w := by
    have e := R.trace_writer w 1
    simp only [Regalia.spec, Regalia.code, ↓reduceIte, one_smul, Rat.cast_one,
      Regalia.symbol_eq_writer] at e
    rw [← e]
    refine LinearMap.ext fun _ => ?_
    simp only [correction, patch, writer_apply, offWriter, map_sub, LinearMap.sub_apply]
  rw [eq]
  constructor
  · exact fun ⟨_,h⟩ => subtract h u v _
  rintro ⟨_,h⟩
  simpa only [sub_sub_cancel] using subtract h u v (R.width w)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
