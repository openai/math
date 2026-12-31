module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.HorizonRead

/-! # Ordinary desk on a horizon, calibration -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

def Profile.seat {n : ℕ} {E : Type} (P : Profile n E) :
    {b : Option P.Aux} → P.Horizon b → P.Desk b
  | none => P.reading
  | some i => P.active i

namespace FieldSetup.QuakeShape

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} (a : S.QuakeShape)
  {p : Nat.Primes} {s : Bool} {d : S.Dial}

local notation "P" => a.profile s
local notation "vot" => S.clock.signed (S.clock.span (S.clock.len d.color))

variable {M : Type*} [AddCommGroup M] [Module ℚ M] [Module ℝ M]

lemma sticker_main (hd : Cursor.Ready (a.arr s) p d)
    (H : S.clock.Panel → M) :
    ∑ w : a.Horizon s none, (a.slab p s d.color w).mass •
        ((P).sticker p (H ∘ (a.arr s).panelEquiv) ((P).seat w)) =
      ∑ j, vot (.inl j) • H (.inl j) := by
  let x := (P).vertexSticker p (H ∘ (a.arr s).panelEquiv)
  refine a.jump_main hd x x (fun j => H (.inl j))
    (fun i => (P).vertexSticker_succ p _ i) (fun i => (P).vertexSticker_succ p _ i) ?_
  rw [smul_add, Nat.cast_smul_eq_nsmul]
  simp only [x, Profile.vertexSticker_zero _ _ _ p.property.one_lt]

lemma sticker_aux (H : S.clock.Panel → M) (i) :
    ∑ w : a.Horizon s (some i), (a.slab p s d.color w).mass •
        ((P).sticker p (H ∘ (a.arr s).panelEquiv) ((P).seat w)) =
      vot (.inr i) • H (.inr i) :=
  a.jump_aux i (H (.inr i))

/-- Mass-weighted calibration on all summands. -/
lemma sum_sticker (hd : Cursor.Ready (a.arr s) p d)
    (H : S.clock.Panel → M) :
    ∑ b : Option S.clock.Aux, ∑ w : a.Horizon s b,
      (a.slab p s d.color w).mass • ((P).sticker p (H ∘ (a.arr s).panelEquiv) ((P).seat w)) =
      ∑ j, vot j • H j := by
  rw [Fintype.sum_option, Fintype.sum_sum_type (fun j => vot j • H j)]
  apply congrArg₂ (· + ·)
  · exact a.sticker_main hd H
  · exact Finset.sum_congr rfl fun i _ => a.sticker_aux H i

end FieldSetup.QuakeShape
end OAI.NumberTheory.Langlands.LatticeModifications
