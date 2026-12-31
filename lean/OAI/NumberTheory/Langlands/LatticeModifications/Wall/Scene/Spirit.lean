module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MatchAPI
public import OAI.AlgebraicGeometry.Langlands.BerkovichSpectra
import OAI.NumberTheory.Langlands.LatticeModifications.Haunt.HauntFrame
import OAI.NumberTheory.Langlands.LatticeModifications.PathDegree
import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns

/-!
# Invariant spirit on a connected path

Mood via `PathDegree`. Dormancy via `HauntFrame`: the legs don't touch
this factor so its MF lattice satisfies Frobenius rotation. Thus its
MF lattice is actually constant by a separation argument (distance to
WB, Frobenius gap plus connectedness). Pull this equality back along
the pointwise match injectivity, then reduce.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

section

variable {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {P : Profile n E}

private lemma stable {σ : Equiv.Perm E} (e) (he : P.Dormant σ e) : P.Dormant σ (σ.symm e) := by
  intro t ht k
  have h := he t ht (k-1)
  rw [sub_eq_add_neg,zpow_add,zpow_neg_one,Equiv.Perm.mul_apply] at h
  exact h

private lemma cycle {D : Tags P A R} (x : D.Framed) (e) (he : P.Dormant D.perm e) :
    (Coset.mk A (D.F x.close)).pier e = (Coset.mk A x.close).pier e := by
  suffices aux : ∀ i, (x.string.lat 0).pier e = (x.string.lat i).pier e by
    simpa only [Tags.Framed.string_lat,Tags.Framed.latFrame_zero, ← x.mk_close] using aux (Fin.last _)
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    obtain ⟨g,hg,hs⟩ := x.string.leg j
    have off : e ≠ (P.step (.inl j)).factor := by
      change e ≠ (P.word.get j).factor
      simpa only [zpow_zero, Equiv.Perm.one_apply] using he (P.word.get j) (List.get_mem ..) 0
    rw [ih, ← hg, ← hs, Coset.pier_mk, Coset.pier_mk,Pi.mul_apply,Step.diag_off _ off,mul_one]

end

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

private lemma final_mer (x : C.Path A) (i : R.I) (z : A →ₐ[F.K] F.K) :
    ((x.strings z i).lat (Fin.last _)).toMer =
      Coset.mk F.osc.WB (x.evalTune z i).close := by
  rw [(x.evalTune z i).mk_close]
  exact congrArg (fun h ↦ h.lat (Fin.last _)) (x.match_strings z i)

private lemma pier [PreconnectedSpace (Berk A)]
    (x : C.Path A) (i : R.I) (z z' : A →ₐ[F.K] F.K) (e : R.E)
    (he : (S.profile i).Dormant R.σ e) :
    ((x.strings z i).lat (Fin.last _)).red.pier e =
    ((x.strings z' i).lat (Fin.last _)).red.pier e := by
  have m : ∀ c : Coset R.n R.E F.W F.Frame, (c.pier e).toMer = c.toMer.pier e :=
    fun c ↦ by cases c; rfl
  have r : ∀ c : Coset R.n R.E F.W F.Frame, c.red.pier e = (c.pier e).red :=
    fun c ↦ by cases c; rfl
  rw [r,r]
  apply congrArg
  apply Coset.toMer_injective
  rw [m,m,final_mer,final_mer]
  exact Haunt.frame R.σ _ stable (x.tune.close i) (fun w ↦ cycle (x.evalTune w i)) z z' e he

theorem Path.spirit [MatchAPI] [PreconnectedSpace (Berk A)]
    {x : C.Path A} {b n} (h : x.Harbor b n) (i : R.I) (z z' : A →ₐ[F.K] F.K) :
    (x.strings z i).spirit = (x.strings z' i).spirit := by
  unfold Tags.String.spirit
  congr 1
  · funext e
    obtain ⟨f,hf,eq⟩ := Path.continuous_degreeAt h i e
    rw [Tags.String.mood,Tags.String.mood, ← eq, ← eq]
    exact (isPreconnected_range hf).subsingleton (Set.mem_range_self _) (Set.mem_range_self _)
  · funext e
    split
    · exact congrArg some (pier x i z z' e ‹_›)
    · rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
