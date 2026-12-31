module

public import OAI.NumberTheory.Langlands.WireSys.Effective
public import OAI.NumberTheory.Langlands.WireSys.CocycleEmb
public import OAI.NumberTheory.Langlands.WireSys.AttainedSub
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.WireSys.Order
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Roots over an attained wire system

A root is a minimal attained splitting extension. This is a property of the
embedding, independent of the specific splitting or bundling of the splitting
problem (`BundleEquiv`). Given a splitting in an attained extension, there is a
root inside, by taking the attained hull.

For a balanced Lie target the deck invariants on any root are exactly the base,
and embeddings extend to roots whenever a splitting is available. Reduce to an
equivalent effective bundle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands
open scoped Ac

universe v
variable {C : Ac.{v}} [Tensor C] {S T E : WireSys C} {X Y : C}

section
variable {G : Type*} [MeasurableSpace G]

namespace Emb
variable (f : S.Emb T) (u : T.Label X G)

/-- Hull after adjoining one label. -/
abbrev hullLabel : T.Sub := (f.range ⊔ T.spanLabel u).attain

theorem range_le_hullLabel : f.range ≤ f.hullLabel u :=
  le_sup_left.trans (Sub.le_attain _)

theorem hullLabel_has : (f.hullLabel u).HasLabel u :=
  spanLabel_le.mp (le_sup_right.trans (Sub.le_attain _))

def toHullLabel : S.Emb (f.hullLabel u).sys :=
  (f.hullLabel u).lift f (range_le_iff.mp (f.range_le_hullLabel u))

@[simp] theorem incl_comp_toHullLabel :
    (f.hullLabel u).incl.comp (f.toHullLabel u) = f := by ext; rfl

theorem image_spanLabel (m : S.Label X G) :
    f.image (S.spanLabel m) = T.spanLabel (f.label m) := by
  simp [le_antisymm_iff, image_le_iff, hasLabel_spanLabel]

theorem image_hullLabel [T.Attained] (g : T.Emb E) :
    g.image (f.hullLabel u) = (g.comp f).hullLabel (g.label u) := by
  rw [hullLabel, image_attain, image_sup, image_spanLabel, ← range_comp]

theorem hullLabel_toHullLabel [T.Attained] :
    (f.toHullLabel u).hullLabel (f.hullLabel_has u).lift = ⊤ := by
  apply (Function.LeftInverse.injective (f.hullLabel u).incl.comap_image)
  rw [image_hullLabel, incl_comp_toHullLabel, Sub.HasLabel.incl_lift, image_top, range_incl]

theorem eq_of_hullLabel (h : f.hullLabel u = ⊤)
    {g g' : T.Emb E} (hf : g.comp f = g'.comp f) (hu : g.label u = g'.label u) :
    g = g' := by
  have e : (⊤ : T.Sub) ≤ g.eqLocus g' := by
    rw [← h]
    exact Sub.attain_le (sup_le (range_le_iff.mpr (fun x ↦
      show g (f x) = g' (f x) from congrArg (fun k : S.Emb E ↦ k x) hf))
      (spanLabel_le.mpr ((g.eqLocus_hasLabel ..).mpr hu)))
      (g.attainClosed_eqLocus g')
  exact Emb.ext (fun _ ↦ e trivial)

end Emb

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G]

/-- Minimal attained splitting extension (using this in the independent
attained setting). -/
structure IsRoot (f : S.Emb T) (X) (p : S.Label (X ⊗ₒ X) G) : Prop where
  canSplit : T.CanSplit X (f.label p)
  minimal {E : WireSys C} [E.Independent] [E.Attained]
    (d : S.Emb E) (e : E.Emb T) (h : e.comp d = f)
    (hs : E.CanSplit X (d.label p)) : e.Surjective

variable [T.Independent] [T.Attained] {f : S.Emb T} {u : T.Label X G} {p : S.Label (X ⊗ₒ X) G}

theorem IsRoot.equiv (hp : IsRoot f X p)
    {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
    {q : S.Label (Y ⊗ₒ Y) H} (h : S.BundleEquiv X p Y q) :
    IsRoot f Y q :=
  ⟨(h f).mp hp.canSplit, fun d e he hs ↦ hp.minimal d e he ((h d).mpr hs)⟩

variable [StandardBorelSpace G]

theorem Splits.toHullLabel (hu : T.Splits X (f.label p) u) :
    (f.hullLabel u).sys.Splits X ((f.toHullLabel u).label p) (f.hullLabel_has u).lift := by
  rw [← (f.hullLabel u).incl.label_splits, ← Emb.comp_label, Emb.incl_comp_toHullLabel,
    Sub.HasLabel.incl_lift]
  exact hu

theorem IsRoot.gen (h : IsRoot f X p) (hu : T.Splits X (f.label p) u) :
    f.hullLabel u = ⊤ := by
  simpa only [Emb.surjective_iff, Emb.range_incl] using
    h.minimal _ _ (f.incl_comp_toHullLabel u) ⟨_, hu.toHullLabel⟩

theorem Emb.hasLabel_of_canSplit [S.Independent] [S.Complete]
    (h : S.CanSplit X p) (hX : 0 < S.mass X)
    (hu : T.Splits X (f.label p) u) : f.range.HasLabel u := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨g,rfl⟩ := (hv.emb f).exists_shift hu ((f.mass_eq X) ▸ hX)
  exact (f.range_hasLabel v).shift g

theorem Splits.isRoot (hu : T.Splits X (f.label p) u) (hX : 0 < S.mass X)
    (hg : f.hullLabel u = ⊤) : IsRoot f X p where
  canSplit := ⟨u, hu⟩
  minimal := by
    rintro R _ _ d e rfl hs
    rw [Emb.comp_label] at hu
    rw [Emb.surjective_iff, eq_top_iff, ← hg]
    exact Sub.attain_le
      (sup_le (e.range_comp_le d) (spanLabel_le.mpr
        (Emb.hasLabel_of_canSplit hs ((d.mass_eq X) ▸ hX) hu))) e.attainClosed_range

theorem Splits.isRoot_toHullLabel (hu : T.Splits X (f.label p) u) (hX : 0 < S.mass X) :
    IsRoot (f.toHullLabel u) X p :=
  hu.toHullLabel.isRoot hX (f.hullLabel_toHullLabel u)

theorem CanSplit.exists_root (h : T.CanSplit X (f.label p)) (hX : 0 < S.mass X) :
    ∃ (E : WireSys C) (_ : E.Independent) (_ : E.Attained) (d : S.Emb E) (e : E.Emb T),
      e.comp d = f ∧ IsRoot d X p :=
  let ⟨u,hu⟩ := h
  ⟨_, inferInstance, inferInstance, _, _, f.incl_comp_toHullLabel u, hu.isRoot_toHullLabel hX⟩

end

attribute [local instance 90] polishSpace_of_lc

variable [S.Independent] [S.Attained] [T.Independent] [T.Attained] [E.Independent] [E.Attained]
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]
  (eff : EffectiveTheorem.{v}) {f : S.Emb T} {p : S.Label (X ⊗ₒ X) G}

include eff

theorem IsRoot.extension (h : IsRoot f X p) (hp : S.Balanced X p)
    (g : S.Emb E) (hs : E.CanSplit X (g.label p)) :
    ∃ k : T.Emb E, k.comp f = g := by
  obtain ⟨H,_,_,_,_,_,q,hq,he⟩ := eff hp
  have h := h.equiv he
  obtain ⟨u,hu⟩ := h.canSplit
  obtain ⟨v,hv⟩ := (he g).mp hs
  obtain ⟨k,hk,-⟩ := hq.extension f hu (h.gen hu) g hv
  exact ⟨k,hk⟩

theorem IsRoot.invariants (h : IsRoot f X p) (hp : S.Balanced X p)
    (x : T.pred Y) (hx : ∀ k : T.Emb T, k.comp f = f → k x = x) :
    f.range.mem x := by
  obtain ⟨H,_,_,_,_,_,q,hq,he⟩ := eff hp
  have h := h.equiv he
  obtain ⟨u,hu⟩ := h.canSplit
  exact hq.invariants f hu (h.gen hu) x hx

theorem IsRoot.invariants_label (h : IsRoot f X p) (hp : S.Balanced X p)
    {A : Type*} [MeasurableSpace A] (m : T.Label Y A)
    (hm : ∀ k : T.Emb T, k.comp f = f → k.label m = m) :
    f.range.HasLabel m :=
  fun s ↦ h.invariants eff hp _ (fun k hk ↦ congrArg (·.cell s) (hm k hk))

end OAI.NumberTheory.Langlands.WireSys
