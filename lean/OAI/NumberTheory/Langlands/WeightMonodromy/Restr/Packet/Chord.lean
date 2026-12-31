module

public import OAI.NumberTheory.Langlands.Prism.Prism
public import OAI.NumberTheory.Langlands.CAT0Defs

/-!
# Synchronization of solar equations

Signature for transferring interpolation equations on specializing
a family of scores. Certified pairs, closed under bounded joins and
positive shifts; transfer holds whenever the means match.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {X Y : Type} [Lattice X] [Ranked X] [BT X] [Dist X]
  [Lattice Y] [Ranked Y] [BT Y] [Dist Y]
  {o : X} {p : Y}

structure Sync (cert : Score L → Score M → Prop) (f : Score L) (f' : Score M) : Prop where
  pair : cert f f'
  nonneg : 0 ≤ f
  nonneg' : 0 ≤ f'
  bounded : f.Bounded
  bounded' : f'.Bounded
  mean : f.mean = f'.mean

structure Chord (P : Prism L o) (Q : Prism M p) where
  mass : rk (⊤ : L) = rk (⊤ : M)
  cert : Score L → Score M → Prop
  zero : cert 0 0
  addConst {f f'} : cert f f' → ∀ {a : ℝ}, 0 ≤ a → cert (f.addConst a) (f'.addConst a)
  sup {f f' g g'} : cert f f' → cert g g' → cert (f ⊔ g) (f' ⊔ g')
  lub {ι : Type} [Nonempty ι] {f : ι → Score L} {f' : ι → Score M} {g g'} :
    (∀ i, cert (f i) (f' i)) →
    IsLUB (Set.range f) g → IsLUB (Set.range f') g' → cert g g'
  send_eq {f f' g g'} : Sync cert f f' → Sync cert g g' →
    P.send f = P.send g → Q.send f' = Q.send g'
  send_interp {f f' g g' h h'} : Sync cert f f' → Sync cert g g' → Sync cert h h' →
    ∀ a, interp (P.send f) (P.send g) a = P.send h →
      interp (Q.send f') (Q.send g') a = Q.send h'

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
