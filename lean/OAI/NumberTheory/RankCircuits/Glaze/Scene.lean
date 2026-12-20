module
-- OAI.NumberTheory.EllipticRank changes: station.
public import OAI.NumberTheory.RankCircuits.Glaze.Plate
public import OAI.NumberTheory.RankCircuits.Glaze.Flashbulb
public import OAI.NumberTheory.RankCircuits.Glaze.Walk
public import OAI.NumberTheory.RankCircuits.Glaze.Congruence
public import OAI.NumberTheory.RankCircuits.Tunnel.DeckMass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Glaze
set_option synthInstance.maxSize 4096
variable (z : Archive)

/-- Pull back arch-coordinate assembly to integral basis. -/
def walk : z.High.Aut := z.High.move z.High z.scope.dusk.symm rfl

variable {I : NSA.Obj.{0}}

/-- Stable under focused operators on key blocks. -/
def Projected (k : z.main.coords → I) (x : z.High.Pt) :=
  ∀ M : z.realGrid, z.Focused M → (∀ i j, k i ≠ k j → M i j = 0) →
    x.leak (z.projector M) x = 0

/-- Ordinary payloads key per lane (independent of embeddings). -/
theorem walk_fixed {k : z.main.coords → I} {x : z.High.Pt}
    (h : z.Projected k x) (lane : ∀ i j, ifst i = ifst j → k i = k j) :
    z.walk x = x := by
  have e : x.leak z.scope.dusk.hom x = 0 :=
    h _ (z.scope.tender_set (o := ⊤)).focused fun i j u =>
      z.main.sunset_off i j fun g => u (lane _ _ g)
  rw [Arena.Obj.leak_eq_owe _ (by rfl)] at e
  have g : z.High.move z.High z.scope.dusk rfl x = x :=
    Arena.Pt.eq_of_le_of_tr_ge (by simpa using e) (by simp)
  simpa [walk,Arena.Obj.move_symm] using
    (congrArg z.walk g).symm

lemma scope_read : z.scope.Reads z.High.obs := by
  change hiSlot.mu ≼ₐ[gS.v] z.High.unit.val
  rw [z.unit_High]
  rtrop

variable {A : z.main.mat}

theorem walk_leak (x y : z.High.Pt)
    (t : z.main.price A ≺ₐ[gS.v] hiSlot.mu) (a : z.scope.Tender z.High.obs (z.main.exposed A)) :
    (z.walk x).leak (z.main.ver hiSlot A) (z.walk y) =
    x.leak (z.projector (z.main.exposed A)) y := by
  rw [walk,Arena.Obj.leak_move,Arena.Obj.leak_move_right,HX.Obj.Iso.symm_symm]
  refine x.leak_congr_obs y fun i => ?_
  rw [Hom.comp_apply,Hom.comp_apply,
    z.main.dusk_ver z.main_slots z.scope_read t a, HX.Obj.Iso.apply_symm_apply]
  rfl

open Station.Scope in
theorem walk_glow {k : z.main.coords ⟶ᵢ I} {x : z.High.Pt}
    (h : z.Projected k x) (t : z.main.price A ≺ₐ[gS.v] hiSlot.mu)
    {u δ ε : ℝˢ} (un : 0 ≤ u) (ut : u ≺ₐ[gS.v] z.scope.pay)
    (dt : gS.Tiny δ) (et : ε ≤ -(2 * z.scope.pay))
    (lamp : Glow u δ ε k (z.main.exposed A)) :
    (z.walk x).leak (z.main.ver hiSlot A) (z.walk x) = 0 := by
  obtain ⟨a,B,b,g,e⟩ := z.scope_read.align un ut dt et lamp
  rw [z.walk_leak x x t a, ← h B b g]
  exact x.leak_congr_obs x e

end OAI.NumberTheory.RankCircuits.Archive
