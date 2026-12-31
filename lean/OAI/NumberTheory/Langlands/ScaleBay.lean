module

public import OAI.NumberTheory.Langlands.EN.Patchbay.Mail
public import OAI.NumberTheory.Langlands.ScaleReplica

/-!
# Default patchbay of a label scale

It is Mail-ready when the rate divisor tends to infinity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open SetTheory.Langlands

open Filter

variable {I : Type} {d : LabScale I}

theorem LabScale.tiny_range_of_few (ht : Tendsto d.R d.U.f atTop)
    {X Y : I → Type} {f : ∀ i, X i → Y i} {n : ℕ} (hf : ∀ᶠ i in d.U.f, Few n (f i)) :
    d.Tiny (fun i => Set.range (f i)) := by
  have hfin : d.Tiny (fun _ => Fin n) := ht.const_div_atTop _
  apply hfin.mono
  exact hf.mono fun i hi => logCard_le_of_card_le (by
    rw [Nat.card_fin, Nat.card_coe_set_eq]
    exact hi.ncard_le)

namespace EN

variable {s : ULScale I}

theorem Patchbay.mail_of_scale (B : Patchbay d.family s)
    (hn : B.S.plan.N = d.nulls) (ht : Tendsto d.R d.U.f atTop) : B.Mail where
  all_map _ _ _ _ := trivial
  small hr hf := by
    rw [hn]
    exact hr.small_iff.mpr (LabScale.tiny_range_of_few ht hf)

variable {G : Geo d.kit}

/-- Default socket on the scale. -/
@[implicit_reducible] def scaleSocket (hr : ∀ A, rate G A = d.rate A) : Socket G where
  plan := d.hasReps.plan d.nulls
  full := d.hasReps.full_plan _
  rates A h := (hr A.lab).trans ((d.rate_eq_zero_iff A.lab).mpr ((d.null_iff A).mp h))

variable [Control G] [Split G] {Gs : I → Geo finiteKit}
  [∀ i, Control (Gs i)] [∀ i, Split (Gs i)]
  (L : GeoUL d.family.lens s Gs G)

/-- Default patchbay. -/
@[implicit_reducible] def GeoUL.patchbay (hr : ∀ A, EN.rate G A = d.rate A) :
    Patchbay d.family s where
  Gs := Gs
  G := G
  L := L
  Ss i := (Gs i).socket
  S := scaleSocket hr

theorem GeoUL.patchbay_mail (hr : ∀ A, EN.rate G A = d.rate A)
    (ht : Tendsto d.R d.U.f atTop) : (L.patchbay hr).Mail :=
  (L.patchbay hr).mail_of_scale rfl ht

end EN
end OAI.NumberTheory.Langlands
