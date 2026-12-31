module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Load

/-!
# Transport at test dyes
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Post

open AG Mint Filter Ordnance Setting Lab Plaques
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ α β : Type} [Finite σ] [Finite τ] {X Y : Node R.k}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

/-- A post has imported an offer from elsewhere. After refinement, every
sector of the offer loads against the same operation here. We may allow
shifting the sector by s and changing the test probe by φ.
-/
def Imports (Q : Post B τ Unit Y)
    (j : ℕ) (η : Y.E) (f : Chord A σ B τ)
    (φ : B.D.CoinProbe → A.D.CoinProbe) (s : ℤ) (u : A.Offer σ) :=
  ∀ᶠ x in B.D.fine, u.CanTest (φ x).V (φ x).plaque ∧
    ∀ δ, Q.Loaded j η (Q.dye (δ+s) x) f (u.test δ (φ x).plaque)

/-- Ferry allows initial transport from any recipe, and also onward
transport of imports. In the latter case the given import must be
unshifted and with the identity chord. (This suffices, since we use the
extra hop just to align levels before a nontrivial move.)
-/
structure Ferries (P : Post A σ Unit X) (Q : Post B τ Unit Y)
    (j : ℕ) (ξ : X.E) (η : Y.E) (f : Chord A σ B τ)
    (φ : B.D.CoinProbe → A.D.CoinProbe) (s : ℤ) : Prop where
  imports : P.Issues j ξ (Q.Imports j η f φ s)
  relay {u} : P.Imports j ξ (.refl ..) id 0 u → Q.Imports j η f φ s u


variable {P : Post A σ Unit X} {Q : Post B τ Unit Y}
    {j : ℕ} {ξ : X.E} {η : Y.E}
    {f : Chord A σ B τ}
    {φ : B.D.CoinProbe → A.D.CoinProbe} {s : ℤ}

lemma Ferries.after {Z : Node R.k} {P₀ : Post A σ Unit Z} {ζ}
    (g : P.Ferries Q j ξ η f φ s)
    (h : P₀.Ferries P j ζ ξ (.refl ..) id 0) :
    P₀.Ferries Q j ζ η f φ s :=
  ⟨fun _ r => g.relay (h.imports r), fun p => g.relay (h.relay p)⟩


lemma Ships.ferries {t}
    (h : P.Ships Q j ξ η f t)
    {b c} (v : P.Valid b) (w : Q.Valid c)
    (lim : Tendsto φ B.D.fine A.D.fine)
    (e : ∀ x δ, t (P.dye δ (φ x)) (Q.dye (δ+s) x)) :
    P.Ferries Q j ξ η f φ s where
  imports := by
    intro _ r
    filter_upwards [lim.eventually v.tests,w.tests] with x hp hq
    exact ⟨hp,fun δ => h (v.ok hp δ) (w.ok hq _) (e x δ) r⟩
  relay {u} imp := by
    filter_upwards [lim.eventually imp,w.tests] with x hp hq
    refine ⟨hp.1,fun δ => h.relay v.soon ?_ (w.ok hq _) (e x δ)⟩
    simpa only [add_zero,id_eq] using hp.2 δ

end WT.Post
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
