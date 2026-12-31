module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Milk
public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel
import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry.Floret
import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Stage
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Manna

/-!
# Harvest from all cofinal widths, via pruning
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Filigree Wall Supply KH _root_.Filter PIT Moray
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {I : Type} {U : UFrame I} {d : Deck U} {u : Face}
  {D : Daylight S} {r : Reservoir} {P : Pantry g}
  {W : WireSys B.N} {turn : W.Emb o.sys}

def Widen : Prop :=
  ∀ {I : Type} {U : UFrame I} {A z} {f : Face} {x},
    Nest U A z → Core A → A.Nonempty → A.face ⊆ f →
    f.supports x → (∀ i ∈ f, A.width i < x i) →
    ∃ C, A ⊆ C ∧ C.face = f ∧ C.width = x ∧ Nest U C z ∧ Hot U C z ∧
      Terrain.On U f C z ∧ ∃ a ∈ A, Fast U C z a

variable [Serre.Available.{0}] (widen : Widen) (bright : o.Bright l D)
include widen bright

lemma Plant.pruning [W.Attained] {p : Plant o l W y}
    (v : p.Valid) (h : p.Sprout D)
    {A z} (on : Terrain.On U p.f A z) (nest : Nest U A z) (core : Core A)
    (ne : A.Nonempty) {b : ℚ} (live : p.Live D b A) (pos : 0 < b) : p.Bloom b U A z := by
  obtain ⟨x,supp,gt,grows⟩ := h b pos A.width
  obtain ⟨C,sub,face,width,nest',hot,on',fast⟩ := widen nest core ne on.face supp gt
  have pb : 0 < (b : ℝ) := by exact_mod_cast pos
  have glow := v.glow on ne nest.mild pb live
  have live' := live.mono sub
  have glow' := v.glow on' hot.nonempty nest'.mild pb live'
  have slots : C.slots = {p.j} := by
    rw [← v.slots, ← face, Face.slots, Badges.face, Finset.image_image]
    rfl
  have melt := Plant.bloom_iff_melt.mp (grows U C z nest' hot face width live')
  exact Plant.bloom_iff_melt.mpr (Notary.Claim.peel bright glow glow'.live sub slots fast melt)

private lemma bill [W.Attained] {m : Sprig g} {pose}
    (eq : m.onYear t j = some pose)
    (nice : (cut turn t f j m pose).Nice D (P.rate D K))
    (h : (cut turn t f j m pose).Sprout D) : P.Floret D K t f j turn m := by
  intro I U A z on nest core b live pos
  unfold Pantry.impression
  simp only [eq]
  obtain ⟨ne,g⟩ := nice.serves on.face live pos
  exact Plant.pruning widen bright nice.toValid h on nest core ne g pos

lemma reap {c} (fuel : Moray.Fuel D r c o l) : Milk o l D r := by
  intro W _ g P y t K f j v turn gate nurse
  obtain ⟨M,_,s,cut,h⟩ := nurse
  refine ⟨_,inferInstance,s,fun m => Pantry.prize t j turn (s.mint m),cut,?_⟩
  intro I U d u berth x b A n tier live pos m
  have r := P.rate_pos D K
  have le : P.rate D K ≤ 8 * P.rate D K := by linarith
  have mng := (gate.campaign fuel berth v).morning cut r le m
  obtain ⟨pose,eq,nice⟩ := seed turn (berth.fits.mono berth.sub) mng
  exact Pantry.Floret.wins (bill widen bright eq nice (h m pose eq nice)) berth tier live pos

end OAI.NumberTheory.Langlands.LatticeModifications.Calla
