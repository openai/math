module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Alignment
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Compass

/-!
# Supplying power to a street radio
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Clip
variable {c : S.Center} {m : c.Chronicle} {A : Ordnance S}
    {d : A.D.Compass} {n : ℕ+} {U : Set A.D.Stone} {X : A.Rig}
    {u : EStamp X.farm.gd}

abbrev Trace (c : S.Center) (X : A.Rig) (u : EStamp X.farm.gd) :=
  Through A.T c.peg X.farm.param u (theatre c)

def Hue (U : Set A.D.Stone) (X : A.Rig) (u : EStamp X.farm.gd) : Prop :=
  ∀ y : X.M.special.space R.home, ratPt y ∈ belt X.M u →
    ∀ (b : Badge S R.home) (l : A.D.Stone), b.White →
      X.r.pick b.inspector l = X.M.special.map.app y → l ∈ U

abbrev Live (c : S.Center) (d : A.D.Compass) (n : ℕ+) (X : A.Rig)
    (u : EStamp X.farm.gd) :=
  Aura c.i X.r d.aim X.M.special.map (belt X.M u) (n : ℕ)

structure Stock (m : c.Chronicle) (d : A.D.Compass) (n : ℕ+) (U : Set A.D.Stone)
    (X : A.Rig) (u : EStamp X.farm.gd) (w : Trace c X u) : Prop where
  vert : u.Vertical X.farm.param
  price : m.market.Prices () n U X vert.imprint
  hue : Hue U X u
  live : Live c d n X u
  signal : ∃ ρ : Radio c X.M u n, Aligned ρ X.r d.aim ∧ w = ρ.through

lemma pool_ι (X : A.Rig) (u : EStamp X.farm.gd) (y) :
    ptMap (pool X.M u).ι y ∈ belt X.M u :=
  (range_red _).subset ⟨_, rfl⟩

lemma Stock.relabel {w : Trace c X u} (hw : Stock m d n U X u w)
    {E : Setting R} (v : E.View A.D) (d' : E.Compass)
    (h : ∀ l, v.project l ∈ U → d'.aim l = d.aim (v.project l)) :
    Stock m d' n (v.project ⁻¹' U) (X.relabel v) u w := by
  have echo {Y : Space R.k} (f : Y ⟶ X.M.special.space)
      (hf : ∀ y, ptMap f y ∈ belt X.M u) {g : Y ⟶ Door R (n : ℕ)}
      (hg : Echo c.i X.r d.aim (f ≫ X.M.special.map) g) :
      Echo c.i (X.relabel v).r d'.aim (f ≫ X.M.special.map) g := by
    intro y b l white p
    rw [h l (hw.hue _ (ptMap_ratPt f y ▸ hf (ratPt y)) b _ white p)]
    exact hg y b _ white p
  refine ⟨hw.vert, m.portable A v n U hw.price, fun y hy b l => hw.hue y hy b _, ?_, ?_⟩
  · intro Y cy f hf
    obtain ⟨g,hg⟩ := hw.live cy f hf
    exact ⟨g,echo f hf hg⟩
  · obtain ⟨ρ,⟨g,hg,hg'⟩,hρ⟩ := hw.signal
    exact ⟨ρ, ⟨g,echo _ (pool_ι X u) hg,hg'⟩,hρ⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
