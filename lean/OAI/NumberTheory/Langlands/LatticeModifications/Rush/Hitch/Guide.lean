module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Hitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Feeds

/-!
# Reindexing mission shifts

Optional eligibility information on a recipe permitting passage
to repetitions (outer or sample-like).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Hitch
open Emission Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S T : Script} [Serre.Available.{0}]
variable {M : Type*} {x : Year K S} {z : ℝ → Year K T}

structure Guide (r : Hitch M x z) where
  ok {J} (V : UFrame J) (h : J → M) (W : J → ℝ) : Prop
  feeds {J J'} {V : UFrame J} {V' : UFrame J'} {h h' W}
    (g : V'.Reindex V) : (h ∘ g =ᶠ[V'.f] h') →
    ok V h W → ok V' h' (W ∘ g) → (r.coil V h W).Feeds g (r.coil V' h' (W ∘ g))

namespace Guide
variable {r : Hitch M x z} {I J : Type} {U : UFrame I} {V : UFrame J}

def Ready (a : Guide r) (b : U.Branch V) (h : J → M) (W : J → ℝ) : Prop :=
  ∀ᶠ i in U.f, a.ok (b.over i) h W

variable {a : Guide r} {b : U.Branch V} {h : J → M} {W : J → ℝ}

lemma feeds_of_ok {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}
    {b' : U'.Branch V'} {f : I' → I} {g : J' → J} {h' : J' → M}
    (e : b.Bridges b' f g) (m : h ∘ g =ᶠ[V'.f] h')
    (ho : ∀ᶠ i in U'.f, a.ok (b.over (f i)) h W)
    (hn : a.Ready b' h' (W ∘ g)) :
    (r.shift b h W).Feeds f g (r.shift b' h' (W ∘ g)) := by
  refine ⟨e,?_⟩
  filter_upwards [ho,hn,b'.eventually_iff.mp m] with i o n k
  exact a.feeds ⟨g,e.traces i⟩ k o n

lemma Ready.feeds {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}
    {b' : U'.Branch V'} (ho : a.Ready b h W)
    {f : U'.Reindex U} {g : J' → J} {h' : J' → M}
    (e : b.Bridges b' f g) (m : h ∘ g =ᶠ[V'.f] h')
    (hn : a.Ready b' h' (W ∘ g)) :
    (r.shift b h W).Feeds f g (r.shift b' h' (W ∘ g)) :=
  feeds_of_ok e m (f.tendsto.eventually ho) hn

lemma Ready.sample {L : Type} {Z : UFrame L}
    {I' J' : L → Type} {U' : ∀ l, UFrame (I' l)} {V' : ∀ l, UFrame (J' l)}
    {b' : ∀ l, (U' l).Branch (V' l)} (ho : a.Ready b h W)
    (f : (Z.bind U').Reindex U) {g : ∀ l, J' l → J} {h' : ∀ l, J' l → M}
    (e : ∀ᶠ l in Z.f, b.Bridges (b' l) (fun i => f ⟨l,i⟩) (g l))
    (m : ∀ᶠ l in Z.f, h ∘ g l =ᶠ[(V' l).f] h' l)
    (hn : ∀ᶠ l in Z.f, a.Ready (b' l) (h' l) (W ∘ g l)) :
    ∀ᶠ l in Z.f, (r.shift b h W).Feeds (fun i => f ⟨l,i⟩) (g l)
      (r.shift (b' l) (h' l) (W ∘ g l)) := by
  have o := f.tendsto.eventually ho
  rw [Z.eventually_bind] at o
  filter_upwards [o,hn,e,m] with l old new br k
  exact feeds_of_ok br k old new

end Guide
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Hitch
