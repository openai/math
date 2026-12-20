module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Price
public import OAI.NumberTheory.RankCircuits.Square.STA.Branch

/-!
# Pricing straight tuple presentations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle SaleRow
set_option synthInstance.maxSize 4096

namespace SaleRow
variable {G : Scale} {κ : Sig G} {C : HX G κ} {X Y : C.Obj}

theorem stripe_neg {n} (f : Fin (n+1) → (X ⟶ₕ Y)) :
    stripe (fun i => -f i) = -stripe f := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    change (-f 0).copair (stripe (fun i => -f i.succ)) = -((f 0).copair (stripe (fun i => f i.succ)))
    rw [ih]
    ext; simp; abel

end SaleRow

namespace Curve.Bundle
variable {z : Station} {X Y : z.C.Obj} {X' X₀ Y' : HPrime → z.H.Obj}

def rack (a : z.curve.Bundle X X') :
    (n : ℕ) → z.curve.Bundle (tuple n X) (fun p => tuple n (X' p))
  | 0 => a
  | n+1 => a.prod (a.rack n)

variable {a : z.curve.Bundle X X'} {a₀ : z.curve.Bundle X X₀} {b : z.curve.Bundle Y Y'}

theorem Shrink.rack {f} (h : a.Shrink a₀ f) (n) :
    (a.rack n).Shrink (a₀.rack n) (fun p => block n (f p)) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact h.prod ih

theorem spec_stripe {p n} {f : Fin (n+1) → _} {f' : Fin (n+1) → _}
    (h : ∀ i, a.Spec b p (f i) (f' i)) :
    (a.rack n).Spec b p (stripe f) (stripe f') := by
  induction n with
  | zero => exact h 0
  | succ _ ih => exact (h 0).copair (ih (fun i => h i.succ))

end Curve.Bundle

namespace Station

inductive Bench (z : Station) :
    {X T : z.C.Obj} → {X' : HPrime → z.H.Obj} → z.curve.Bundle X X' → (T ⟶ₕ X) → Prop
  | mk {X X'} (c : Cover z.yard X X') (s : c.Straight) : Bench z c.label c.base.cold.proj

namespace Bench
variable {z : Station} {X Y T R : z.C.Obj} {X' Y' : HPrime → z.H.Obj}
    {a : z.curve.Bundle X X'} {b : z.curve.Bundle Y Y'} {f : T ⟶ₕ X} {g : R ⟶ₕ Y}
    (h : z.Bench a f)

include h

theorem prod (k : z.Bench b g) : z.Bench (a.prod b) (f.prod g) := by
  obtain ⟨c,s⟩ := h
  obtain ⟨d,t⟩ := k
  rw [c.prod_label]
  exact .mk _ (s.prod t)

theorem rack (n) : z.Bench (a.rack n) (block n f) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact h.prod ih

theorem pole_le (k : z.Bench b g) (m : X ⟶ₕ Y) :
    (a.pole b m + b.vol : z.G.R) ≤ₐ[z.h.v] z.height ((f.prod g).preimage m.graph).zone := by
  obtain ⟨_,s⟩ := h
  obtain ⟨_,t⟩ := k
  exact s.pole_le t m _

end Bench
end Station
end OAI.NumberTheory.RankCircuits.Square
