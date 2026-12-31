module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSignet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.Convention

/-!
# Reading trait matches and fitting a signet

Supplement to Blaze.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open _root_.CategoryTheory AG Space

/-- Abbreviation keeps the unitBall algebra instance simple. -/
abbrev ReadAt {R : Roster} {S : Shape R} {K : FieldOver R.toGround}
    (C : Scene S K) (T : Trait S) (N : Precision S) (t : unitBall K.K) : Prop :=
  ∃ e, C.At (T.offset N t e)

/-- From tags coming from the trait, with a polynomial spelling matched there,
to an offset reading. -/
theorem offset_of_match {R : Roster} {S : Shape R} {K : FieldOver R.toGround}
    {C : Scene S K} (b : TraitPoint S) (f : b.B →ₐ[R.k] unitBall K.K)
    (h : C.At (fun i => f (core.proj R.p _ (b.q i))))
    {T : Trait S} {N : Precision S} (m : ∃ e, Matches b.backdrop T N e) :
    ReadAt C T N (f b.π) := by
  obtain ⟨e,m⟩ := m
  let x : b.backdrop.base b.B := 𝟙 _
  have he := m x
  change (ofPoint b.q).app (𝟙 _) =
    T.adjust N ((ofPoint (X := R.line) b.t).app (𝟙 _)) (e.app x) at he
  erw [ofPoint_id,ofPoint_id] at he
  let g := f.comp (core.proj R.p b.B).hom
  refine ⟨fun i => g (e.app x i), ?_⟩
  have hp (i) : f (core.proj R.p _ (b.q i)) =
      T.offset N (f b.π) (fun j => g (e.app x j)) i := by
    rw [he]
    change g (T.eval b.t i + Precision.power b.t (N i) * e.app x i) =
      T.eval (g b.t) i + Precision.power (g b.t) (N i) * g (e.app x i)
    rw [map_add,T.map_eval,map_mul]
    cases N i <;> simp [Precision.power]
  exact (funext hp) ▸ h

/-- Capturing an offset reading by a diadem. -/
theorem spell {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {I : Type} [Fintype I] [DecidableEq I]
    (g : Rise l I) (z : g.Tags)
    (T : Trait (g.shape g.base)) (N : Precision (g.shape g.base))
    (t : unitBall l.field.K) (nz : t ≠ 0) (sm : ‖t‖ < 1)
    (read : ReadAt (g.scene g.base z) T N t)
    (n : ℕ) :
    ∃ D : Diadem g, D.A.T = T ∧ D.A.N = N ∧ D.stamp.t = t ∧ D.floor = n ∧ D.Fits z := by
  let α := g.panel g.base
  let b : Signet l I :=
    { t, nonzero := nz, small := sm
      q := fun i j => T.q (α.symm (i,j))
      vanish := fun i j => T.vanishes _
      N := fun i j => N (α.symm (i,j)) }
  refine ⟨⟨b,n⟩, ?_, ?_, rfl, rfl, ?_⟩
  · apply Trait.ext
    funext i
    exact congrArg T.q (α.symm_apply_apply i)
  · funext i
    exact congrArg N (α.symm_apply_apply i)
  · obtain ⟨e,h⟩ := read
    intro i j
    refine ⟨e (α.symm (i,j)), ?_⟩
    have p := h (α.symm (i,j))
    let a (j : g.Panel) := z j.1 j.2
    change (a (α (α.symm (i,j)))).α = _ at p
    rw [α.apply_symm_apply] at p
    exact p

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
