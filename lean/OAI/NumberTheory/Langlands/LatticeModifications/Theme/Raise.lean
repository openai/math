module

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Augment
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Listed
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Calculus of record augmentation rates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply Filter
open scoped Topology

namespace Theme.Rate

variable {I : Type} {U : UFrame I} {F : Face} {K : I → Kit}
variable {s t u : I → Scale} {r q : ℝ}

theorem of_factors (h : ∀ᶠ i in U.f, ∀ a ∈ (K i).tokens, (s i).factor a = (t i).factor a) :
    Rate U F K s t 1 := by
  intro m g
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h,g] with i e b
  have eq : (s i).unit (m i) = (t i).unit (m i) :=
    Finset.prod_congr rfl fun a k => e _ (b.2 k)
  rw [eq,div_self ((t i).unit_pos _).ne']

theorem refl : Rate U F K s s 1 :=
  of_factors (.of_forall fun _ _ _ => rfl)

theorem trans (h : Rate U F K s t r) (k : Rate U F K t u q) :
    Rate U F K s u (r*q) := by
  intro m a
  exact ((h m a).mul (k m a)).congr (fun i =>
    div_mul_div_cancel₀ ((t i).unit_pos _).ne')

theorem symm (h : Rate U F K s t r) (pos : 0 < r) :
    Rate U F K t s r⁻¹ := by
  intro m a
  exact ((h m a).inv₀ pos.ne').congr fun _ => inv_div ..

theorem mono {G : Face} {L : I → Kit}
    (h : Rate U F K s t r) (face : G ⊆ F) (slots : G.slots = F.slots)
    (k : ∀ᶠ i in U.f, (L i).tokens ⊆ (K i).tokens) :
    Rate U G L s t r :=
  fun m a => h m ((a.and k).mono fun _ e =>
    ⟨⟨e.1.1.1.trans slots,e.1.1.2.1,e.1.1.2.2.enlarge face⟩,e.1.2.trans e.2⟩)

end Theme.Rate

namespace Theme

variable {I : Type} {U : UFrame I} {S : Theme I}
variable {F G : Face} {m n : S.Records} {r : ℝ}
variable {A B : S.Patch} {d e : Deck U}

theorem Records.Augment.kit (h : Records.Augment U F m G n r)
    (sn : ∀ᶠ i in U.f, (n i).Sound) :
    ∀ᶠ i in U.f, m.kit i ≤ n.kit i :=
  (sn.and h.enlarges).mono fun _ k => Tray.kit_mono k.1.names k.2.sub

theorem Records.Augment.self (m : S.Records) (face : F ⊆ G) (slots : F.slots = G.slots) :
    Records.Augment U F m G m 1 :=
  ⟨face,slots,.of_forall (fun _ => .refl _),one_pos,.refl⟩

abbrev Patch.deckScale (A : S.Patch) (d : Deck U) :=
  fun i => A.scale i (d.tray i)


theorem Patch.OK.augments (hm : A.OK d m) (hn : B.OK e n) (ve : e.Valid)
    (face : F ⊆ G) (slots : F.slots = G.slots) (sub : d ⊆ e) (a : Agree d m n)
    (pos : 0 < r) (s : Rate U F d.kit (A.deckScale d) (B.deckScale e) r) :
    Records.Augment U F m G n r := by
  refine ⟨face,slots,hm.enlarges hn sub a,pos,?_⟩
  have p : Rate U F d.kit m.scale (A.deckScale d) 1 := .of_factors hm.scale
  have q : Rate U F d.kit (B.deckScale e) n.scale 1 :=
    .of_factors (hn.scale.mono fun i k t b => (k _ ((Deck.kit_mono ve sub i).1 b)).symm)
  simpa only [one_mul,mul_one] using
    ((p.trans s).trans q).mono (L := m.kit) (G := F) (fun _ h => h) rfl
      (hm.tray.mono fun _ e =>
        (congrArg (fun t : Tray => t.kit.tokens) e).subset)

end Theme

end OAI.NumberTheory.Langlands.LatticeModifications
