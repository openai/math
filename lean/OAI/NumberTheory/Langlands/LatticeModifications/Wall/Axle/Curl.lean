module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Transverse

/-!
# Orbit isolation persists at higher levels; curling by the wing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


open Filter

lemma shade_self (b : Badge S R.home) (l : ℕ) : spot (b.low l) ∈ b.shade l :=
  (S.gd l).subset_hull (Set.mem_singleton _)

lemma closed_shade (b : Badge S R.home) (l : ℕ) : IsClosed (b.shade l) :=
  (S.gd l).isClosed_hull _

lemma stable_shade (b : Badge S R.home) (l : ℕ) : (S.gd l).Stable (b.shade l) :=
  (S.gd l).stable_hull _

lemma shade_restrict (b : Badge S R.home) {l m : ℕ} (le : (l:ℕ∞) ≤ m) :
    b.shade m ⊆ ptMap (S.forget le) ⁻¹' b.shade l := by
  refine GD.hull_min (Set.singleton_subset_iff.mpr ?_)
    ((closed_shade _ _).preimage (continuous_ptMap _))
    ((stable_shade b l).preimage (S.forgetMap le))
  rw [Set.mem_preimage,spot_map,Badge.forget_low]
  exact shade_self b l

abbrev land (S : Shape R) := R.meadow S.Rung

def post {X : Space R.k} (x : X R.home) : pt R.k ⟶ X :=
  (ptIso _).hom ≫ ofPoint x

abbrev stub (m : ℕ) (f : land S ⟶ S.atlas ⊤) : land S ⟶ S.atlas m :=
  f ≫ S.forget le_top

structure Hair (b : Badge S R.home) (f : land S ⟶ S.atlas ⊤) (m : ℕ) : Prop where
  starts : (stub m f).app (zero S) = b.low m
  trims : ∃ s, IsOpen s ∧ spot (zero S) ∈ s ∧
    ∀ z ∈ s, ptMap (stub m f) z ∈ b.shade m → z = spot (zero S)

variable {b : Badge S R.home} {f : land S ⟶ S.atlas ⊤}

lemma Isolated.hair (h : Isolated b f) (first : f.app (zero S) = b.data) :
    ∀ᶠ m in atTop, Hair b f m := by
  obtain ⟨l,s,op,center,clean⟩ := h
  refine eventually_atTop.mpr ⟨l,fun m hm => ⟨?_,s,op,center,?_⟩⟩
  · rw [stub,comp_app,first]; rfl
  intro z hz sh
  have le : (l : ℕ∞) ≤ m := by exact_mod_cast hm
  have : stub l f = stub m f ≫ S.forget le :=
    hom_ext fun _ _ => (S.forget_forget ..).symm
  refine clean z hz ?_
  change ptMap (stub l f) z ∈ _
  rw [this, ptMap_comp]
  exact shade_restrict b le sh

variable {m : ℕ} [NeZero m]

lemma Hair.transverse [WingIsolation R] (h : Hair b f m) :
    Transverse (stub m f) (post (zero S)) := by
  obtain ⟨s,op,center,clean⟩ := h.trims
  apply transverse_of_orbit op center
  intro z hz v src tgt
  apply clean z hz
  rw [← src,stable_shade b m v,tgt]
  change ptMap _ (spot _) ∈ _
  rw [spot_map,h.starts]
  exact shade_self b m

abbrev runway (S : Shape R) (m : ℕ) := land S ×ₛ S.loft m

def start (S : Shape R) (m : ℕ) : runway S m R.home := (zero S,loft.zero)

def curl (m : ℕ) [NeZero m] (f : land S ⟶ S.atlas ⊤) :
    runway S m ⟶ S.atlas m :=
  (S.atlasAct m).fan m (stub m f)

lemma Hair.first (h : Hair b f m) :
    (curl m f).app (start S m) = b.low m := by
  change (S.atlasAct m).act _ _ _ = _
  refine Eq.trans ?_ ((S.atlasAct _).act_one _)
  exact (S.atlasAct _).act_congr
    (show (wingActor _ loft.zero)⁻¹ = 1 by rw [wingActor_zero,inv_one]) h.starts

lemma Hair.loose [WingIsolation R] (h : Hair b f m) :
    IsolatedAt (curl m f) (post (start S m)) := by
  have : post (start S m) = prod.lift (post (zero S)) (S.loftOrigin m) := by
    apply hom_ext
    intro A _
    refine Prod.ext rfl ?_
    change (S.loft m).map (fromBase A) loft.zero = (S.loftOrigin m).app _
    erw [←Reframe.origin_zero,←(S.loftOrigin m).naturality]
    rfl
  rw [this]
  exact h.transverse

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
