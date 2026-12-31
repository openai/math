module

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Records.Rate
public import OAI.NumberTheory.Langlands.LatticeModifications.Regulator
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fountain
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Quadrature of scale changes

With patches using fuel regulators, the unit rate can be
measured by purely macroscopic data: one limiting ratio per slot.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Filter
open scoped Topology

variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

/-- Macroscopic ratios for comparing two schedules. -/
structure Schedule.Quotients (s : I → Schedule c) (r : V.Reindex U) (t : J → Schedule c)
    (F : Face) (p : ℕ → ℝ) : Prop where
  pos : ∀ k ∈ F.slots, 0 < p k
  lim : ∀ a ∈ F, Tendsto (fun j => (s (r j)).pixel a / (t j).pixel a) V.f (𝓝 (p a.1))

variable {s : I → Schedule c} {t : J → Schedule c}
variable {r : V.Reindex U} {F : Face} {p : ℕ → ℝ}

theorem Schedule.Quotients.sub (h : Quotients s r t F p)
    {G : Face} (w : G ⊆ F) : Quotients s r t G p :=
  ⟨fun _ hk => h.pos _ (Finset.image_subset_image w hk), fun _ ha => h.lim _ (w ha)⟩

namespace Theme.Patch

/-- Recipe for scale on all trays. -/
def Fueled (A : S.Patch) (U : UFrame I) (q : Fuel) (s : I → Schedule c) : Prop :=
  ∀ᶠ i in U.f, A.scale i = q.regulator (s i)

namespace Fueled
variable {A : S.Patch} {B : T.Patch} {q : Fuel} {d : Deck U} {e : Deck V}

theorem factors (a : A.Fueled U q s) (b : B.Fueled V q t) (v : e.Valid)
    (sub : ∀ᶠ j in V.f, d.tray (r j) ⊆ e.tray j)
    (eq : ∀ᶠ j in V.f, ∀ u ∈ d, ∀ c ∈ u.shape, (s (r j)).pixel c = (t j).pixel c) :
    ∀ᶠ j in V.f, ∀ tkn ∈ (d.tray (r j)).kit.tokens,
      (A.scale (r j) (d.tray (r j))).factor tkn =
        (B.scale j (e.tray j)).factor tkn := by
  filter_upwards [r.tendsto.eventually a,b,sub,eq] with j ha hb hs he _ ht
  rw [ha,hb]
  refine q.regulator_congr (v.tray_names j) hs ?_ ht
  intro u hu
  obtain ⟨_,h,rfl⟩ := Finset.mem_image.mp hu
  exact he _ h

theorem mono (a : A.Fueled U q s)
    {e : Deck U} (v : e.Valid) (sub : d ⊆ e) :
    ∀ᶠ i in U.f, ∀ tkn ∈ (d.tray i).kit.tokens,
      (A.scale i (d.tray i)).factor tkn =
        (A.scale i (e.tray i)).factor tkn := by
  filter_upwards [a] with i ha _ ht
  rw [ha]
  exact q.regulator_sub _ (v.tray_names i) (Deck.tray_mono sub i) ht

theorem rate (a : A.Fueled U q s) (b : B.Fueled V q t)
    (P : Schedule.Quotients s r t F p) {x : S.Records} {y : T.Records}
    (v : e.Valid) (sub : ∀ᶠ j in V.f, d.tray (r j) ⊆ e.tray j)
    (hx : x.decks d F) (k : A.OK d x) (l : B.OK e y) :
    x.Rate r y F (∏ i ∈ F.slots, p i) where
  pos := Finset.prod_pos P.pos
  tendsto := by
    have h : Tendsto (fun j => ∏ i ∈ F.slots,
        (s (r j)).pixel (i,F.name i) / (t j).pixel (i,F.name i)) V.f
        (𝓝 (∏ i ∈ F.slots, p i)) :=
      tendsto_finsetProd _ (fun _ hi => P.lim _ (Face.name_mem hi))
    refine h.congr' ?_
    filter_upwards [r.tendsto.eventually a,b,sub,r.tendsto.eventually k.scale,l.scale,
      r.tendsto.eventually hx.kit,r.tendsto.eventually hx.finalMarker.valid]
      with j ha hb hs hk hl he hm
    let i := r j
    let m := x.mark F i
    let T := d.tray i
    have hw : m.word ⊆ T.kit.tokens := by
      change m.word ⊆ (d.kit i).tokens
      rw [← he]
      exact hm.2
    rw [ha] at hk
    rw [hb] at hl
    have g : (x.scale i).unit m = (q.regulator (s i) T).unit m :=
      Finset.prod_congr rfl fun _ ht => hk _ (hw ht)
    have n := v.tray_names j
    have g' : (y.scale j).unit m = (q.regulator (t j) T).unit m :=
      Finset.prod_congr rfl fun _ ht => (hl _ ((Tray.kit_mono n hs).1 (hw ht))).trans
        (q.regulator_sub _ n hs (hw ht)).symm
    have inj : Set.InjOn m.token (m.slots : Set ℕ) :=
      fun _ _ _ _ e => congrArg Token.slot e
    change _ = (x.scale i).unit m / (y.scale j).unit m
    rw [g,g', q.regulator_unit,q.regulator_unit,q.scale_unit,q.scale_unit,
      mul_div_mul_left _ _ ((q.proxy T).unit_pos m).ne',
      ← Finset.prod_div_distrib, Marker.word, Finset.prod_image inj]
    rfl

end Fueled
end Theme.Patch
end OAI.NumberTheory.Langlands.LatticeModifications
