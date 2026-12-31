module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Issue

/-!
# Unions of orders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable {I D ι : Type} {M : Machine I}

namespace Orders

variable {r u : Orders M D}

theorem motion_of_le (e : r ≤ u) {n fee} {q : Motion M n} (h : r.motion fee q) :
    u.motion fee q :=
  e.motion _ _ h

theorem fired_of_le (e : r ≤ u) {b p f} (h : r.fired b p f) : u.fired b p f :=
  e.fired _ _ _ h

theorem apart_of_le (e : r ≤ u) {n} {d : Fin n → D} (h : r.apart d) : u.apart d :=
  e.apart _ h

instance : PartialOrder (Orders M D) where
  le_refl _ := ⟨fun _ _ => id, fun _ _ _ => id, fun _ => id⟩
  le_trans _ _ _ e f := ⟨
    fun _ _ h => motion_of_le f (motion_of_le e h),
    fun _ _ _ h => fired_of_le f (fired_of_le e h),
    fun _ h => apart_of_le f (apart_of_le e h)⟩
  le_antisymm r u e f := by
    cases r; cases u
    congr
    · funext _ _ _
      exact propext ⟨motion_of_le e, motion_of_le f⟩
    · funext _ _ _
      exact propext ⟨fired_of_le e, fired_of_le f⟩
    · funext _ _
      exact propext ⟨apart_of_le e, apart_of_le f⟩

instance : SemilatticeSup (Orders M D) where
  sup := max
  le_sup_left _ _ := ⟨fun _ _ => Or.inl, fun _ _ _ => Or.inl, fun _ => Or.inl⟩
  le_sup_right _ _ := ⟨fun _ _ => Or.inr, fun _ _ _ => Or.inr, fun _ => Or.inr⟩
  sup_le _ _ _ e f := ⟨
    fun _ _ h => Or.elim h (motion_of_le e) (motion_of_le f),
    fun _ _ _ h => Or.elim h (fired_of_le e) (fired_of_le f),
    fun _ h => Or.elim h (apart_of_le e) (apart_of_le f)⟩

theorem Pulses.mono {U fee Y} {g : Pulse M Y} (h : r.Pulses U fee g) (e : r ≤ u) :
    u.Pulses U fee g :=
  fun _ hi => motion_of_le e (h _ hi)

end Orders

namespace Office

variable [AddCommGroup D] {o : Office M D} {s : Station I} {a : Range I}
  {h : Heading D ι} {r u : Orders M D}

theorem approves_orders : o.Approves s a h (o.orders s a h) :=
  ⟨fun _ _ => id, fun _ _ _ _ => id, fun _ => id⟩

theorem Approves.mono (h₁ : o.Approves s a h u) (e : r ≤ u) : o.Approves s a h r :=
  ⟨fun _ _ p => h₁.motion _ _ (Orders.motion_of_le e p),
    fun _ _ _ hp p => h₁.fired _ _ _ hp (Orders.fired_of_le e p),
    fun _ p => h₁.apart _ (Orders.apart_of_le e p)⟩

theorem Approves.sup (h₁ : o.Approves s a h r) (h₂ : o.Approves s a h u) :
    o.Approves s a h (r ⊔ u) :=
  ⟨fun _ _ p => Or.elim p (h₁.motion _ _) (h₂.motion _ _),
    fun _ _ _ hp p => Or.elim p (h₁.fired _ _ _ hp) (h₂.fired _ _ _ hp),
    fun _ p => Or.elim p (h₁.apart _) (h₂.apart _)⟩

end Office

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
