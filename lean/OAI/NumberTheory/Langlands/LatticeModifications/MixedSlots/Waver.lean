module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Stamp
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Separation

/-!
# Using spellings through moving tags

Finite permissions case.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall

private lemma vary {G : Ground} (K : FieldOver G) {z z' : Tag G.p K.K}
    (t : unitBall K.K) (ht : t ≠ 0)
    (q) (N : Option ℕ+) (someN : N.isSome)
    (fit : lockAt K z t q N)
    (near : z'.α - z.α ∈ Tags.integralDepth G.p K.K (-Real.log ‖Precision.power t N‖))
    (std : ∃ x h, z' = Tag.standard _ x h) :
    lockAt K z' t q N := by
  let d := Precision.power t N
  have nz : d ≠ 0 := by
    cases N with
    | none => cases someN
    | some n => exact pow_ne_zero _ ht
  have hd := Exchange.dvd_of_loss nz near
  obtain ⟨x,h,rfl⟩ := std
  obtain ⟨e,ee⟩ := fit
  rw [Tag.standard_α, ee, sub_sub_sub_cancel_left] at hd
  have key : d ∣ Polynomial.aeval t q + d * e - x := by
    have dv := map_dvd WittVector.constantCoeff hd
    rw [map_sub] at dv
    simpa using dv
  obtain ⟨f,hf⟩ := key
  refine ⟨e-f, ?_⟩
  rw [Tag.standard_α, mul_sub, ← add_sub_assoc, ← hf, sub_sub_cancel]

lemma waver {I : Type} {v : Word l} {r : Run I v} {u : Filter I} (hr : r.Valid u)
    (s : Signet l ↥v.a.slots)
    (fit : s.Fits (fun j => v.v.tag j))
    (fin : s.FiniteTest) :
    ∀ᶠ i in u, (∀ j : v.a.slots, ((r.v i).quake j).Standard) →
      s.Fits (fun j => (r.v i).tag j) := by
  have near (j : v.a.slots) (k) :=
    hr.depth _ j.2 k (-Real.log ‖Precision.power s.t (s.N j k)‖)
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr (near j)]
    with i hi std j k
  exact vary _ _ s.nonzero _ _ (fin j k) (fit j k) (hi j k) (std j k)

lemma finiteTest
    {I : Type} [Fintype I] [DecidableEq I] {g : Rise l I} (D : Diadem g)
    (fin : ∀ j, (D.A.N j).isSome) :
    D.stamp.FiniteTest := by
  suffices h : ∀ z : g.Panel, (D.stamp.N z.1 z.2).isSome from fun i j => h ⟨i,j⟩
  exact (g.panel g.base).surjective.forall.mpr fin

lemma Trial.waver (a : Trial w) (d : Stamp w)
    (fit : d.Fits w.tags) (fin : ∀ j, (d.A.N j).isSome) :
    ∀ᶠ i in a.U.f, (∀ b, ∀ j : w.Slots b, (((a.run b).v i).quake j).Standard) →
      d.Fits (a.tags i) := by
  have f b := finiteTest (d.diadem b) (fun j => fin (w.panel w.base b j))
  filter_upwards [eventually_all.mpr fun b =>
    MixedSlots.waver (a.valid b) _ (fit b) (f b)] with i hi std b
  exact hi b (std b)

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
