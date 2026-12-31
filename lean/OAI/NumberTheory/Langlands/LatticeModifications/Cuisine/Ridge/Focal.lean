module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Copies
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Geo
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Traverse
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Early flights, placements and spots through a copy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter
open scoped Ac

open Tide Emission

section
variable {I J : Type} {s : Station I} {s' : Station J}
variable {M : Machine I} {N : Machine J} {w : Qty} {n : ℕ}
variable {φ : Flight M n} {ψ : Flight N n}
variable {a : Stereo.Sticker I}

lemma fits (h : Early s φ) (ne : s.F.Nonempty)
    (k : a.Focal s) (X : Battery M) :
    Fits s φ a.mark (.word a.bag X) := by
  refine ⟨?_, ?_⟩
  · rw [Batch.use_word]
    filter_upwards [k.same,k.gate,h.batch] with i e g b
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    apply (b t ht').not_ge
    rcases e t ht with e | e
    · rw [e]
      exact g ne
    · exact e.2
  · filter_upwards [k.gate,k.allowed.valid,k.marked,h.before] with i g u m e
    exact e _ (m.1.subset.trans u) (g ne)

lemma fits_new (h : Early s φ) (ne : s.F.Nonempty)
    (v : φ.Valid s w) {f : J → I} (g : Tendsto f s'.U.f s.U.f)
    (eq : ∀ᶠ j in s'.U.f, ψ.all j = φ.all (f j))
    (kit : ∀ᶠ j in s'.U.f, s.K (f j) ≤ s'.K j)
    (k : a.Focal s) (Y : Battery N) :
    Fits s' ψ (a.mark ∘ f) (.word (a.bag ∘ f) Y) := by
  obtain ⟨d,m⟩ := fits h ne k φ.ped
  rw [Batch.use_word] at d
  refine ⟨?_, ?_⟩
  · rw [Batch.use_word]
    filter_upwards [g.eventually d,eq] with j d e
    rw [e]
    exact d
  · have t : ∀ᶠ i in s.U.f, (a.mark i).word ⊆ (s.K i).tokens := by
      filter_upwards [k.marked,k.allowed.valid] with i h z using h.1.subset.trans z
    filter_upwards [g.eventually v.setup.usage.valid,g.eventually t,eq,g.eventually m,kit]
      with j u t e m c
    rw [e]
    intro x hx y hy
    rw [Kit.score, Kit.score, ← c.2 x (u hx), ← c.2 y (t hy)]
    exact m _ hx _ hy


lemma expand {U : UFrame I} {S : Theme I} {m : S.Records} {F G : Face}
    (v : φ.Valid (m.station U F) w) (sub : F ⊆ G) :
    φ.Valid (m.station U G) w :=
  { v with setup :=
    { v.setup with
      approaches := v.setup.approaches.enlarge sub
      usage := { v.setup.usage with
        fits := v.setup.usage.fits.mono fun _ t => t.enlarge sub } } }

end

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I J : Type} {n : ℕ}
variable {x : Lot K I} {y : Lot K J}

abbrev boxAt (x : Lot K I) (t : Buoy I K) (φ : Flight x.M n) :=
  φ.box x.v (t.batch x)

variable {t : Buoy I K} {φ : Flight x.M n} {ψ : Flight y.M n}
variable {B : Bight x y} {w : Qty}

omit [Serre.Available] in
lemma fits_old (ne : x.hedge.st.F.Nonempty) (h : Early x.hedge.st φ)
    (ht : t.Valid x) : Fits x.hedge.st φ t.mark (t.batch x) :=
  fits h ne ht.focal _

lemma fits_right (G : Bridge B) (ne : x.hedge.st.F.Nonempty) (h : B.Copies φ ψ)
    (v : φ.Valid x.hedge.st w) (ht : t.Valid x) :
    Fits y.hedge.st ψ (t.reindex B.g).mark ((t.reindex B.g).batch y) :=
  fits_new h.early ne v G.follow.tendsto h.same G.follow.kits ht.focal _

lemma vertex_sound (X : Geo x) (ne : x.hedge.st.F.Nonempty) (h : Early x.hedge.st φ)
    (v : φ.Valid x.hedge.st w) (ht : t.Valid x) (k) :
    Sound x ((boxAt x t φ).obj k) := by
  obtain ⟨_,a⟩ := X.float ht
  exact X.sound (swell v a (fits_old ne h ht) k)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
