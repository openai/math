module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.TrajWindow
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof

/-!
# Compactness of gauge motions on tiers
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

lemma fieldGauge_red (j : l.J) :
    Gauge.map (Frame.red p _) (l.field.gauge j) = J.gauge j := by
  ext e i r
  let z := (J.gauge j e).val i r
  refine (Frame.red_of (Laurent.map (CpUnram.resLift p) z)).trans ?_
  have h : (unitBall.residue _).comp (CpUnram.resLift p) = .id _ :=
    RingHom.ext (CpUnram.residue_resLift _)
  change Laurent.map _ (Laurent.map _ z) = z
  rw [← RingHom.comp_apply, ← Laurent.map_comp,h,Laurent.map_id]; rfl

lemma bounded_shift {q : l.Quake} {s} {x : q.String s} {j : l.J} {a b}
    (hx : x.Bounded a) (hy : (q.shift j x).Bounded b) :
    (J.gauge j).Bounded (a+b) := by
  unfold Tags.String.Bounded at hx hy
  rw [Quake.shift_lat] at hy
  generalize x.lat (Fin.last _) = t at *
  cases t; rename_i y
  change (Gauge.map (Frame.red p _) (l.field.gauge j * y)).Bounded b at hy
  change (Gauge.map (Frame.red p _) y).Bounded a at hx
  rw [map_mul,l.fieldGauge_red] at hy
  simpa [add_comm] using hy.mul hx.inv

lemma shifts_compact (a b : ℤ) :
    ∃ K : Set l.J, IsCompact K ∧ ∀ {q : l.Quake} {s} {x : q.String s} {j : l.J},
      x.Bounded a → (q.shift j x).Bounded b → j ∈ K :=
  ⟨_,J.compact_bounded (a+b),fun hx hy => l.bounded_shift hx hy⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
