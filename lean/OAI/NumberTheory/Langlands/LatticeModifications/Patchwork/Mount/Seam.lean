module

public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Mount
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Augment
import OAI.NumberTheory.Langlands.LatticeModifications.Scope

/-!
# Subdeck records from a common assay
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Patchwork


open Supply Filter

namespace Mount
lemma mark {m : Marker} {t} (h : t ∈ m.word) : ∃ n k, t.kind = .mark n k := by
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨_,_,rfl⟩

variable {I : Type} {T : Theme I} {U : UFrame I}
  (p : Mount U) (n : T.Records) (r : I → Scale)

/-- One station's restriction of the common record, and
verification of its scale factors on the station inventory. -/
structure Seam (d : Deck U) (k : T.Records) : Prop where
  sub : d ⊆ p.all
  decks : k.decks d p.F
  sound : ∀ᶠ i in U.f, (k i).Sound
  broad : ∀ᶠ i in U.f, (n i).Enlarges (k i)
  factors : ∀ᶠ i in U.f, ∀ t ∈ (k.kit i).tokens, (∃ n b, t.kind = .mark n b) →
    (k i).scale.factor t = (r i).factor t

variable {p n r} {d e : Deck U} {k l : T.Records}

lemma Valid.decks (v : p.Valid) (h : d ⊆ p.all) (g : d.Nonempty)
    (a : ∀ᶠ i in U.f, (k i).tray = d.tray i) :
    k.decks d p.F :=
  ⟨v.all.sub h,g,fun _ b => (v.all_shape (h b)).symm.subset,a⟩

lemma Valid.seam (v : p.Valid) (r : I → Scale)
    (a : ∀ᶠ i in U.f, (n i).tray = p.all.tray i ∧ (n i).Sound)
    (h : d ⊆ p.all) (g : d.Nonempty) :
    ∃ k, p.Seam n r d k := by
  let k : T.Records := fun i => ⟨d.tray i, (n i).plan, r i⟩
  refine ⟨k,h,v.decks h g (.of_forall fun _ => rfl),?_,?_,.of_forall fun _ _ _ _ => rfl⟩
  · filter_upwards [a] with i b
    refine ⟨(v.all.sub h).tray_names i,b.2.on_tray.mono ?_⟩
    rw [b.1]
    exact v.all.sigils_sub h i
  · filter_upwards [a] with i b
    exact ⟨b.1.symm ▸ Deck.tray_mono h i,fun _ _ => rfl⟩

lemma Seam.aug (a : p.Seam n r d k) (b : p.Seam n r e l) (h : d ⊆ e) :
    Theme.Records.Augment U p.F k p.F l 1 := by
  have g : ∀ᶠ i in U.f, (l i).Enlarges (k i) := by
    filter_upwards [a.decks.tray,b.decks.tray,a.broad,b.broad] with i ki li x y
    change (k i).tray = _ at ki
    change (l i).tray = _ at li
    constructor
    · rw [ki,li]; exact Deck.tray_mono h i
    · intro w m
      rw [← x.agrees _ m]
      refine (y.agrees _ (m.trans ?_)).symm
      rw [ki,li]
      exact b.decks.valid.sigils_sub h i
  refine ⟨fun _ _h => _h,rfl,g,one_pos,fun m x => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [a.factors,b.factors,g,x] with i f₁ f₂ e mi
  refine ((div_eq_one_iff_eq (Scale.unit_pos _ _).ne').mpr ?_).symm
  refine Finset.prod_congr rfl fun t ht => ?_
  exact (f₁ _ (mi.2 ht) (mark ht)).trans (f₂ _ (Tray.tokens_mono e.sub (mi.2 ht)) (mark ht)).symm

end Mount

end OAI.NumberTheory.Langlands.LatticeModifications.Patchwork
