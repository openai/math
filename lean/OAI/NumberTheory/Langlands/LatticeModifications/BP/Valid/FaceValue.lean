module

public import OAI.NumberTheory.Langlands.LatticeModifications.Royal

/-!
# Face value as an exactly credited salary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP

open Lab XP

variable {ι σ κ : Type} {L : Lab σ} {A : Scene L} {m : Seal.Mode}
  [Finite σ] [BookLaw]

theorem Valid.credit_draw {M : Lab κ} {X : Gadget A M} {p : Route σ κ}
    (v : Valid m p X) (a : Venue.Writer σ) :
    ∃ k, Credit m p X (some (Venue.promote p a)) k ((A.sec m).draw a) := by
  obtain ⟨i,_,f⟩ := v.license.draw_through a
  exact ⟨_,_,i,f, v.sold.sold.draw v.staffed v.license a, fun _ => rfl⟩

theorem Valid.credit_width {M : Lab (Option σ)} {X : Gadget A M}
    (v : Valid m (railPath σ) X)
    (p : Regalia ι) (u : ι → σ → ℝ) :
    ∃ k, Credit m (railPath σ) X
      (some (p.width (fun i => duo (u i) 0))) k
      (fun Z => p.width u ((A.sec m).P.χ Z)) := by
  have e := p.trace_writer u 1
  simp only [Regalia.spec, Regalia.code, ↓reduceIte, one_smul, Rat.cast_one,
    Regalia.symbol_eq_writer] at e
  unfold Regalia.width
  rw [e]
  exact v.credit_draw _

variable {M : Lab (Option σ)} {X : Gadget A M}

theorem Valid.gap_width (v : Valid m (railPath σ) X)
    (p : Regalia ι) (u : ι → σ → ℝ)
    (gap : ((A.sec m).C.Obj → ℂ) →ₗ[ℂ] ℂ)
    {wage} {r : ℂ} {k}
    (cr : Credit m (railPath σ) X none k
      (fun Z => wage Z - r * p.width u ((A.sec m).P.χ Z)))
    {l d}
    (vanish : ∀ {f k}, Credit m (railPath σ) X none k f → gap f = 0)
    (formula : ∀ {a f k}, Credit m (railPath σ) X (some a) k f → gap f = a l - a d) :
    gap wage = r *
      (p.width (fun i => duo (u i) 0) l - p.width (fun i => duo (u i) 0) d) := by
  obtain ⟨_,val⟩ := v.credit_width p u
  rw [← formula val, ← smul_eq_mul, ← map_smul, ← sub_eq_zero, ← map_sub]
  exact vanish cr

end OAI.NumberTheory.Langlands.LatticeModifications.BP
