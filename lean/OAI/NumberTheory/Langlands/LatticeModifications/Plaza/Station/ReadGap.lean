module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.ReadStep
public import OAI.NumberTheory.Langlands.LatticeModifications.GapWalk.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise

/-!
# A heard record is just its deviation from baseline
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open Filter

open ArithmeticIntersections Arith Supply Solo Wall DG Emission Oriel XP
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}] [Serre.Available.{0}]
  [Db.Law] {W : Palace S}

variable {I : Type} {U : UFrame I} {H : Station W U}

namespace Station
variable {c : Seal.Mode} {e : H.spool} {y : H.Y c e} {ψ : (H.readCat c).Obj → ℂ}

variable (H y ψ) in
abbrev rootGap (q : H.Pulse) (t : ℚ) :=
  Oriel.gap (H.P.seat.years I) U (H.P.seat.dials I) H.p.degree c H.G H.recd y.O.root
    (GapWalk.paint (H.P.seat.lights q.o I) H.G H.a t H.recd) ψ

lemma heard_iff [BureauAPI] [WhAPI] (hc : c.up) (hψ : IsCharge (C := (H.readCat c).triCat) ψ)
    {q : H.Pulse}
    (back : (H.P.seat.lights q.o I).Backed U H.G H.a H.recd (H.P.seat.dials I) H.p.degree)
    {b d : ℂ} {t : ℚ} :
    H.Heard q y ψ b d t ↔
    0 ≤ t ∧ H.rootGap y ψ q t = b - H.baseline y ψ + (t : ℂ)^H.m / H.m.factorial * d := by
  let price := (t : ℂ)^H.m / H.m.factorial * d
  have move (Z) : ψ Z = b + price ↔
      ψ Z - H.baseline y ψ = b - H.baseline y ψ + price := by
    rw [sub_add_eq_add_sub, sub_left_inj]
  constructor
  · rintro ⟨Z, ⟨f, hf⟩, hZ⟩
    have ht := hf.choose
    exact ⟨ht, ((hf.carve back).gap_eq hψ).trans ((move Z).mp hZ)⟩
  · rintro ⟨ht, eq⟩
    obtain ⟨Z, f, hf⟩ := WhAPI.exists_record back hc c y.O.root _ ht
    exact ⟨Z, ⟨f, hf⟩, (move Z).mpr (((hf.carve back).gap_eq hψ).symm.trans eq)⟩

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
