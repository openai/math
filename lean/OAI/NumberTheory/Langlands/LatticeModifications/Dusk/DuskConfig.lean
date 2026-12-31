module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskEntry
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ConfigExist

/-! From a general field setup to a P5 configuration. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dusk
open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]

structure Filling (E : GField) (n : ℕ) where
  ι : ClosureHom ℚ F
  incl : ClosureHom F E
  square : incl.comp ι = E.base
  d : Lists n (F →ₐ[ℚ] E)
  even : Even d.L
  base : d.clock.Color
  short : d.Short d.clock base
  ratLen : d.clock.RatLen base

theorem filling (E : GField) (n : ℕ) (hn : 2 ≤ n) (s : F →ₐ[ℚ] E) :
    Nonempty (Filling (F := F) E n) := by
  let j := E.emb.comp s.toRingHom
  let a := ClosureHom.ofEmb (algebraMap ℚ F) j j.toRatAlgHom.commutes
  have le : LField.of a ≤ E.toLField := by
    erw [LField.of, ClosureHom.ofEmb_emb]
    exact LField.ofEmb_le s.toRingHom fun _ => rfl
  obtain ⟨d, eq⟩ := exists_config_of_split a E le n 1 hn Nat.one_pos
  rw [← eq]
  exact ⟨⟨a, d.incl, d.square, d.d, d.even, d.base, d.short, d.ratLen⟩⟩

variable (S : FieldSetup F)

def config : Config F :=
  let f := (filling S.split S.n S.hn S.emb_nonempty.some).some
  ⟨f.ι, S.n, S.conductor,
    ⟨S.hn, S.hb, S.split, f.incl, f.square, f.d, f.even, ban S, fun hp => (notMem_ban_iff _).mp hp,
      f.base, f.short, f.ratLen⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Dusk
