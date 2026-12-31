module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Shadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Spill

/-!
# Arithmetic consequence: spilling earlier plans

In particular, earlier calculations can be brought
up to new precision not just for the comparison at basic
chamber recipe level, but when using pan-power with the
Scale results.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal

open AG Ordnance Lab WT Lamp Mint

variable {R : Roster} {S : Shape R}

variable {A B : Ordnance S} {σ τ : Type}
variable [Finite σ] [Finite τ] [ReelBase R]
variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  {d : Dial S σ} {w : Dial S τ} {n : ℕ+} {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}

section

variable {a : ℕ} {q : Eon} {h : q.Valid S a} {i : R.I}

variable {X : (A.usingLabels B.D).Cell (h.layer i Unit)}
  {Y : B.Cell (h.layer i Unit)}

variable {j : ℕ} {ξ : (h.node i Unit).E} {g : Gem n X Y}
  {r : (homePost (A.usingLabels B.D) d h i Unit).Recipe j ξ X}
  {s : (homePost B w h i Unit).Recipe j ξ Y}

open Plaques Setting

def Shadow.carry (v : Shadow f g r s) (p) :
    Offer.Carry A r.offer s.offer (chord A B n f) 0 p where
  map := token d w f g
  base := rfl
  good := v.good
  lit := v.lit
  script := v.script
  subway := .of_tunnel v.square.choose_spec.1
  runs δ x _ := by
    rintro _ y hx hy rfl D
    rw [add_zero]
    exact v.hears (Dye.one δ (flood (homePost B w h i Unit).U x.plaque)) hx hy D
  reserved _ _ _ := ⟨.of_tunnel v.square.choose_spec.1, fun hs => hs.elim⟩

end

variable [ReelLegend R] [Full S]

lemma Zoom.spills (z : Zoom A B n)
    (body : B.Body) (valid : w.Valid) (inc : d.Includes w f) (i j e) :
    WT.Spills A B d w (chord A B n f) i j e := by
  intro a x u
  obtain ⟨Y,⟨g⟩⟩ := z.rise u.cell
  obtain ⟨s,v⟩ := Full.shadow body valid inc g u.recipe
  exact ⟨⟨⟨u.year.1,u.year.2.1,z.floor.trans u.year.2.2⟩, Y, s⟩,
    fun _ _ _ h => ⟨h.test,h.large⟩, ⟨v.carry _⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal
