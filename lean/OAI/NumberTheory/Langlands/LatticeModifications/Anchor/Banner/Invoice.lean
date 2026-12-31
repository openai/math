module
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Banner

/-! # Invoices: rational fare requests -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Banner

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {ℓ : Nat.Primes} {l : S.Scope ℓ} {a : S.QuakeShape} {I : Type}

structure Invoice (b : Banner l a) (v : I → Venue l (fun _ => a)) where
  port : Portico S
  q : ℚ × ℚ
  c : b.Centers v

variable {b : Banner l a} {v : I → Venue l (fun _ => a)}

namespace Invoice
variable (d : b.Invoice v)
abbrev plaint : b.Plaint v := ⟨d.port,(d.q.1,d.q.2),d.c⟩
abbrev left := b.left d.port d.c
abbrev right := b.right d.port d.c
abbrev Valid := d.plaint.Valid
abbrev Good := d.plaint.Good
end Invoice

lemma Plaint.Good.round {U} {Ω} {d : b.Plaint v} (h : d.Good U Ω) :
    ∃ t : b.Invoice v, t.Good U Ω ∧ d.port = t.port ∧ d.c = t.c ∧ d.q ≤ t.plaint.q := by
  obtain ⟨x, h1, h2⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr h.fits.2.2)
  obtain ⟨y, h3, h4⟩ := exists_rat_btwn (lt_sub_comm.mp h2)
  exact ⟨⟨d.port,(x,y),d.c⟩,⟨⟨h.reads,⟨h.fits.1.trans h1,h.fits.2.1.trans h3,
    lt_sub_iff_add_lt'.mp h4⟩,h.nears⟩,h.inside⟩, rfl, rfl,h1.le,h3.le⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Banner
