module

public import OAI.NumberTheory.Langlands.LatticeModifications.Basin.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Dresser
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
public import OAI.NumberTheory.Langlands.LatticeModifications.Install
import OAI.NumberTheory.Langlands.LatticeModifications.Silk
import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style.Sky
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw

/-!
# Having a place at the table

We can get a rank dress even at this level. And with a style ready
across the table, we have the basic readiness for that lineup.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

open FieldSetup in
lemma Twilight.Style.Ready.spun {p} {l : S.Scope p}
    {s : Twilight.Style S} (h : s.Ready l) : h.cradle.nest.Spun := by
  obtain ⟨m, r⟩ := h.arranged
  let a : l.Rig := ⟨s.a, false, s.J, m, r⟩
  have idle (z : S.Timbre p) :
      ∃ e : (h.cradle.nest.cue z).String false ≃ a.String (turned 0 z),
        Scope.Quake.Spin 0 e ∧ ∀ B d,
          e ((h.cradle.nest.pose h.cradle.ready z B d).string false) =
            a.cm B (turned 0 z) := by
    have : turned 0 z = z := by
      funext i; cases i <;> simp [turned]
    rw [this]
    exact ⟨Equiv.refl _, .nil .., fun _ _ => rfl⟩
  choose e spin cm using idle
  exact ⟨⟨h.cradle.ready, a, 0, 0, e, spin, cm⟩⟩

namespace Basin

open ArithmeticIntersections Arith FundamentalCurve Dusk Couture Twilight

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {W : Palace S} {T : Tower W.B} [T.ProductLaws]

theorem hasDress [Dresser] [W.Equipped] [W.Installed]
    (a : Watch W T) (d : Entry W T) (L : T.Lock) :
    Nonempty (RankDress L.unary.op W.M) :=
  ((W.silk_actual d.donor.p d.donor.eval).of_emb
    ((a.sheet d.donor).still.comp L.unarySub.incl)).hasDress

theorem Table.ready {I : Type} [Finite I] [Nonempty I]
    (z : Table W T I) (s : Style S) (h : ∀ i, s.Ready (z.entry i).l) :
    (z.walk s h).Ready := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j, _⟩ := (h i).active
  exact {
    finite := inferInstance
    attained := z.level.unary_attained
    independent := inferInstanceAs z.level.unary.Independent
    ordinary := (h i).ordinary
    ramp := fun k => .of_resolved ((h k).resolved _)
    leg := ⟨j⟩
  }

end Basin
end OAI.NumberTheory.Langlands.LatticeModifications
