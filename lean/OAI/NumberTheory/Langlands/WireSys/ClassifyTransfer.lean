module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Classify
public import OAI.NumberTheory.Langlands.WireSys.Compression
import OAI.NumberTheory.Langlands.WireSys.AttainedSub

/-!
# Transport classification to stably generated intervals

A commuting square of wire embeddings, with columns i,j from scalar to full
and horizontal f,g embeddings over a tensor functor F:

    S → T
    ↓   ↓
    S'→ T'

Suppose i admits a classification by some deck relation. Then j admits a
classification as well provided f hits all predicates on objects from F
and these objects generate stably.

The transferred deck relation has a simple compatibility meaning:
a splitting is assigned a given homomorphism if there's a splitting on
the left assigned it with scalar mixed edge to the right splitting.
Thus for instance if originally deck is obtained by action on the
splitting, we now use compatibility with the action seen in wires by
comparison via scalar connectors; no need to construct the full action.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac
open Meter
universe u

variable {C : Ac.{u}} [Tensor C] {S S' : WireSys C}
  {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

namespace Sub

variable [StandardBorelSpace G] [S.Independent] [S.Complete] {U : S.Sub}
  [U.sys.Attained] {X Y Z : C} {u : S.Label X G} {v : S.Label Y G} {w : S.Label Z G}

theorem HasLabel.change_left (hu : U.HasLabel (u.cross v)) (hX : 0 < S.mass X)
    (hY : 0 < S.mass Y) (hZ : 0 < S.mass Z) :
    U.HasLabel (u.cross w) ↔ U.HasLabel (v.cross w) :=
  ⟨fun hw => hasLabel_of_lcyl (((hasLabel_cyl12 hZ).mpr hu).inv.hasMul
      ((hasLabel_cyl13 hY).mpr hw) (HasMul.inv_left (u.triangle_cross v w))) hX,
    fun hv => hu.chain hv hY⟩

theorem HasLabel.change_right (hv : U.HasLabel (v.cross w))
    (hY : 0 < S.mass Y) (hZ : 0 < S.mass Z) :
    U.HasLabel (u.cross v) ↔ U.HasLabel (u.cross w) :=
  ⟨fun hu => hu.chain hv hY, fun hw => (hasLabel_cyl12 hZ).mp
    (((hasLabel_cyl13 hY).mpr hw).hasMul (hv.lcyl X).inv
      (HasMul.inv_right (u.triangle_cross v w)))⟩

end Sub

namespace Emb

variable {D : Ac.{u}} [Tensor D] {T T' : WireSys D} {F : TFun C D}
  (i : S.Emb S') (j : T.Emb T') (f : S.EmbOver F T) (g : S'.EmbOver F T')
  (sq : ∀ {X : C} (x : S.pred X), j (f x) = g (i x))
  (surj : ∀ X : C, Function.Surjective (fun x : S.pred X => f x))

/-- The deck relation via scalar connector on a generating wire. -/
@[expose]
def AcrossDeck {K : Type} [Group K] [TopologicalSpace K] [TopologicalSpace G]
    (Deck : ∀ {X : C}, S'.Label X G → (K →ₜ* G) → Prop)
    {Y : D} (u : T'.Label Y G) (φ : K →ₜ* G) : Prop :=
  ∃ (X : C) (v : S'.Label X G), i.HasProfile v ∧ Deck v φ ∧
    j.range.HasLabel (u.cross (g.label v))

variable {X Y : C} {Z : D}
include sq

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
lemma label_pairLabel (p : S.Label (X ⊗ₒ Y) G) :
    j.label (f.pairLabel p) = g.pairLabel (i.label p) := by
  apply Meter.ext
  intro E _
  change j (T.map (F.mul X Y).inv (f (p.cell E))) =
    T'.map (F.mul X Y).inv (g (i (p.cell E)))
  rw [RawPP.Hom.app_map, sq]

variable [StandardBorelSpace G] [S'.Independent] [S'.Complete]

lemma split_across {p : S.Label (X ⊗ₒ X) G} {u : S'.Label X G}
    (hu : S'.Splits X (i.label p) u) :
    T'.Splits (F X) (j.label (f.pairLabel p)) (g.label u) := by
  rw [label_pairLabel i j f g sq]
  exact g.splits.mpr hu

lemma HasProfile.across {u : S'.Label X G} (hu : i.HasProfile u) :
    j.HasProfile (g.label u) := by
  obtain ⟨_, hp, he⟩ := hu
  exact ⟨_, hp.over f, split_across i j f g sq he⟩

include surj

lemma scalar_cross_iff (u : S'.Label X G) (v : S'.Label Y G) :
    j.range.HasLabel ((g.label u).cross (g.label v)) ↔ i.range.HasLabel (u.cross v) := by
  rw [← g.pairLabel_cross, hasLabel_range, hasLabel_range]
  constructor
  · rintro ⟨r, e⟩
    obtain ⟨r, rfl⟩ := f.surjective_pairLabel (surj _) r
    rw [label_pairLabel i j f g sq] at e
    exact ⟨r, push_injective (by simp) e⟩
  · rintro ⟨r, e⟩
    exact ⟨f.pairLabel r, (label_pairLabel i j f g sq r).trans (congrArg _ e)⟩

variable [S.Complete] [T'.Independent] [T'.Attained]
  (wide : ∀ Z : D, 0 < T.mass Z → ∃ (X : C) (A : D),
    0 < T.mass A ∧ Nonempty (IsoA (Z ⊗ₒ A) (F X)))

include wide

lemma across_split
    (hs : ∀ {X : C} {p : S.Label (X ⊗ₒ X) G}, S.IsCocycle X p → S'.CanSplit X (i.label p))
    {p : T.Label (Z ⊗ₒ Z) G} (hp : T.IsCocycle Z p) :
    ∃ u, T'.Splits Z (j.label p) u ∧
      ∃ (X : C) (v : S'.Label X G), i.HasProfile v ∧
        j.range.HasLabel (u.cross (g.label v)) := by
  obtain ⟨X, A, ha, ⟨e⟩⟩ := wide _ hp.pos
  obtain ⟨q, hq, r, hr⟩ := hp.compress f surj ha e
  obtain ⟨v, hv⟩ := hs hq
  obtain ⟨u, hu, huv⟩ := (hr.emb j).transport (split_across i j f g sq hv)
    (((hq.over f).emb j).pos)
  exact ⟨u, hu, X, v, ⟨q, hq, hv⟩, j.hasLabel_range.mpr ⟨r, huv⟩⟩

variable {K : Type} [Group K] [TopologicalSpace K] [TopologicalSpace G] [T.Attained]

theorem Classifies.transfer
    {Deck : ∀ {X : C}, S'.Label X G → (K →ₜ* G) → Prop}
    (hd : i.Classifies Deck) :
    j.Classifies (i.AcrossDeck j g Deck) where
  splits hp := by
    obtain ⟨_, hu, _⟩ := across_split i j f g sq surj wide hd.splits hp
    exact ⟨_, hu⟩
  total {Z} {u} hu := by
    have hz := hu.pos
    obtain ⟨p, hp, hu⟩ := hu
    obtain ⟨u', hu', X, v, hv, h⟩ := across_split i j f g sq surj wide hd.splits hp
    obtain ⟨k, rfl⟩ := hu'.exists_shift hu hz
    obtain ⟨φ, hφ⟩ := hd.total (hv.shift k)
    refine ⟨φ, X, v.shift k, hv.shift k, hφ, ?_⟩
    rw [show g.label (v.shift k) = (g.label v).shift k from push_shift .., cross_shift]
    exact h
  realizes φ := by
    obtain ⟨X, u, hu, du⟩ := hd.realizes φ
    have h := hu.across i j f g sq
    refine ⟨_, _, h, X, u, hu, du, ?_⟩
    obtain ⟨p, _, e⟩ := h
    exact j.hasLabel_range.mpr ⟨p, e⟩
  mixed {X} {Y} {u} {v} {φ} {ψ} hu hv du dv k := by
    have := j.attainClosed_range.attained
    obtain ⟨X', u', hu', du', huu⟩ := du
    obtain ⟨Y', v', hv', dv', hvv⟩ := dv
    have h : j.range.HasLabel ((u.shift k).cross (g.label (u'.shift k))) := by
      rw [show g.label (u'.shift k) = (g.label u').shift k from push_shift .., cross_shift]
      exact huu
    rw [← j.hasLabel_range,
      h.change_left hu.pos (hu'.across i j f g sq).pos hv.pos,
      hvv.change_right hv.pos (hv'.across i j f g sq).pos,
      scalar_cross_iff i j f g sq surj, i.hasLabel_range]
    exact hd.mixed hu' hv' du' dv' k

end Emb

end OAI.NumberTheory.Langlands.WireSys
