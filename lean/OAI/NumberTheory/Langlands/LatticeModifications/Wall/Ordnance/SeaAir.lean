module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Freight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Encore
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Credit

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance

open Lab _root_.Filter

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : B.ChartBook τ}
    {f : Chord A σ B τ}


lemma Quote.Leg.opening {X Y} {x : b.shelf.Active X} {y : d.shelf.Active Y}
    (j : Freighter f x y) {m : Meter (d.q Y)} {t r K}
    (h : m.CapAt (rx f.width 1) t r K) :
    (j.meter m).Cap t r K :=
  fun _ hs => h _ (hs.pass_old j.pass)

lemma Offer.Rate.exported {w : A.Offer σ} {t r K}
    (h : w.Rate b t r K)
    {P s k} (g : w.Menu P s k) :
    ∀ᶠ X : A.Rig in atTop, ∀ {x : b.shelf.Active X}
      (a : w.House P s k b x)
      {Y} {y : d.shelf.Active Y} (j : Freighter f x y)
      (m : Meter (d.q Y)) (M),
      m.CapAt (rx f.width 1) t r M →
      ∀ c, ‖Offer.plate a c (m.eval ∘ j.hom.script)‖ ≤ K*M*‖P.step c‖ := by
  filter_upwards [h g] with X h x a Y y j m M hcap
  exact h a _ M (j.opening hcap)

namespace Freight

open ChartBook _root_.Topology

def pool (p : Freight b d f) (V : Ultrafilter d.Spot) : Filter b.Spot where
  sets := {s | ∀ᶠ X : A.Rig in atTop, ∀ᶠ y : d.Spot in (V : Filter d.Spot),
    ∀ {x : b.shelf.Active X} (j : Freighter (Y := y.rig) f x y.active), p.ships j →
      (⟨_,x,j.meter y.meter⟩ : b.Spot) ∈ s}
  univ_sets := Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ _ => trivial
  sets_of_superset h g := Eventually.mono h fun _ h => h.mono fun _ h _ j i => g (h j i)
  inter_sets h g := (Eventually.and h g).mono fun _ ⟨h,g⟩ =>
    (h.and g).mono fun _ ⟨h,g⟩ _ j k => ⟨h j k,g j k⟩

variable {p : Freight b d f} {V : Ultrafilter d.Spot}
    {U : Ultrafilter b.Spot}
    (hi : (V : Filter d.Spot) ≤ d.season)
include hi

omit hi in
lemma pool_mem {s} : s ∈ p.pool V ↔ ∀ᶠ X : A.Rig in atTop, ∀ᶠ y : d.Spot in (V : Filter d.Spot),
    ∀ {x : b.shelf.Active X} (j : Freighter (Y := y.rig) f x y.active), p.ships j →
      (⟨_,x,j.meter y.meter⟩ : b.Spot) ∈ s := Iff.rfl
lemma Good.breeze (pg : p.Good) (sb : b.Scaffold) :
    ∃ U : Ultrafilter b.Spot, (U : Filter b.Spot) ≤ p.pool V := by
  let := sb.ample
  have : (p.pool V).NeBot := by
    suffices ∅ ∉ p.pool V by exact ⟨fun h => this (by rw [h]; trivial)⟩
    intro g
    have h := pool_mem.mp g
    obtain ⟨X,x,c⟩ := (sb.active.and h).exists
    obtain ⟨y,c,g⟩ := (c.and ((high.mono_left hi).eventually (pg.launch x))).exists
    obtain ⟨j,k⟩ := g y.active
    exact c j k
  exact ⟨Ultrafilter.of _,Ultrafilter.of_le _⟩

lemma Carries.now {u v} (h : p.Carries u v)
    (w : (U : Filter b.Spot) ≤ p.pool V)
    {c} (n : Now U u c) :
    Now V v c := by
  obtain ⟨s,t,h,rfl,rfl⟩ := h
  apply now_of hi
  intro S hS
  change t ⁻¹' S ∈ (V : Filter d.Spot)
  by_contra no
  have bad : ∀ᶠ y in (V : Filter d.Spot), t y ∉ S :=
    Ultrafilter.compl_mem_iff_notMem.mpr no
  have e : ∀ᶠ x in (U : Filter b.Spot), s x ∉ S :=
    w (pool_mem.mpr (Eventually.mono h fun X h =>
      (bad.and ((high.mono_left hi).eventually h)).mono fun y ⟨g,h⟩ x j k hS =>
        g (by rw [show t y = _ from h j k y.meter]; exact hS)))
  obtain ⟨_,h,g⟩ := ((n s rfl).eventually (eventually_mem_set.mpr hS)).and e |>.exists
  exact g h

omit hi

lemma pool_high : p.pool V ≤ b.season := by
  intro S h
  have h := (in_season (· ∈ S)).mp h
  apply pool_mem.mpr
  exact h.mono fun _ h => Eventually.of_forall fun _ _ _ _ => h _ _

lemma pool_cap {t r K}
    (h : ∀ᶠ y in (V : Filter d.Spot), y.meter.CapAt (rx f.width 1) t r K) :
    ∀ᶠ x in p.pool V, x.meter.Cap t r K := by
  apply pool_mem.mpr
  exact Eventually.of_forall fun _ => h.mono fun _ h _ j _ => j.opening h

end Freight

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
