module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.DeformAPI
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Reel

/-!
# Deformation keeping vertex data constant
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open Tags Profile
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

def FrameStill {u v : S.clock.Panel → StringTag p} (d : ℝ)
    (L : (a.play l u).Pair) (M : (a.play l v).Pair) : Prop :=
  L.label = M.label ∧
    ∃ (x : ((a.play l u).tags false).Framed) (y : ((a.play l v).tags false).Framed),
      x.string = L.string false ∧ y.string = M.string false ∧ x.data = y.data ∧
        Framed.Alike (Fr.ideal p d) x y

/-- Variant of the basic extension, retaining information on the
frame matching. -/
theorem extend_still {Z : Type} {t : Z → S.clock.Panel → StringTag p}
    {r : Subring (Z → FrameC p)} {o : Z} {d : ℝ}
    (hr : UniformRing r) (ht : RegularTags r t o (fun _ => d))
    {s : Set S.Leg} (h : a.Concord s)
    (fixed : ∀ z i, i ∈ s → t z (.inl i) = t o (.inl i))
    (L₀ : (a.play l (t o)).Pair) :
    ∃ L : ∀ z, (a.play l (t z)).Pair, ExtendsPair r o (fun _ => d) L₀ L ∧
      ∀ z z', FrameStill d (L z) (L z') := by
  obtain ⟨x,hx⟩ := Framed.string_surjective (L₀.string false)
  obtain ⟨_,hb,hb'⟩ := ht.deep
  have pos := hb.trans_le (hb' o)
  choose y hy using fun z => lift_framed pos (ht.small z) x
  have center : y o = x := (hy o).self (framed_ok ..) pos
  have data := (fun z => (hy z).data)
  have lift : VertexData.Lift (P := a.profile false) r (fun z => (y z).data) := by
    rw [funext data]
    exact .const hr.const _
  obtain ⟨L,e,matchL⟩ := extend_by_frames ht hr ht.deep h fixed y lift
    (fun _ z => (data z).trans (data o).symm)
    (fun z => by rw [center]; exact (hy z).toAlike) (L₀ := L₀) (by rw [center,hx])
  exact ⟨L,e,fun z z' =>
    ⟨(e.touch z).label.symm.trans (e.touch z').label, y z, y z', matchL z, matchL z',
      (data z).trans (data z').symm,(hy z).toAlike.symm.trans (hy z').toAlike⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
