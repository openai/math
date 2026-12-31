module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tint
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Twin

/-!
# Reading the dial of a wheel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply Probe Filter _root_.CategoryTheory
open scoped Ac

variable {I σ β : Type} [Finite σ]

section

variable {B : Bench} {r r' : Graded B.N Grade} {S : Tokens}
variable [Finite β] {n : ℕ}

private theorem grab [TintLaw] {J : Type} [Finite J]
    (P : Panel r J β) (d : β) (u : r.Covers r' S)
    (inside : ∀ j, P.word j ⊆ S) (w : Finset J) :
    (P.grab d w).clone r' = (P.dye (pasteDye r r')).grab d w := by
  have obj := u.obj (Housed.deg
    (show P.bag w ⊆ S from Finset.biUnion_subset.mpr fun j _ => inside j))
  refine Car.Twin.clone_eq ⟨obj, ?_⟩
  erw [← TintLaw.grab P _ _ d w (TintLaw.paste u) inside]
  simpa using ArrowEq.seq (ArrowEq.rfl (f := (P.grab d w).arr))
    ((ArrowEq.tensor (ArrowEq.rfl (f := aid _)) (paste_arrow _ obj)).map B.F)

private theorem frame [TintLaw] (c : Capsule r n β) (d : β) (u : r.Covers r' S)
    (inside : (c.frame d).Inside S) :
    (c.frame d).clone r' = (c.dye (pasteDye r r')).frame d := by
  exact congrArg (fun g => Grid.Frame.mk c.k (.mk _ c.word g) c.anchor c.aux)
    (funext (grab c.panel d u inside.rack))

variable {m : σ → ℕ}

private theorem arrow (F : Atlas.Frame r m) (G : Atlas.Frame r' m)
    (u : r.Covers r' S) (i : F.Inside S)
    (e : F.clone r' = G) (p : G.pkt = F.pkt)
    {x y} (f : bundle m x ⟶ bundle m y) :
    (F.arrow f).Twin (p ▸ G.arrow f) := by
  subst G
  exact i.arrow u f

end

theorem Forge.dialLaw [TintLaw] [WheelLaw] [GridLaw] : DialLaw where
  calibrated ok b := by
    have h := (WheelLaw.licit b ok).ready b
    exact {
      accepts := fun l => h.ok l.level
      go := fun {l k} f => h.go (x := l.level) (y := k.level) f
      id := h.line.map_id
      comp := h.line.map_comp
      add := h.toLive.lineAdd
      rank := h.rank
      label := h.label
      koszul := h.koszul
    }
  uses ok b := fun {l k} f =>
    (WheelLaw.licit b ok).uses b (s := ⊥) (fun _ => .of_forall fun _ => le_rfl)
      (x := l.level) (y := k.level) f
  twin {I M σ _ D ι _ p x _ _} ok b {R} q hu := by
    refine ⟨fun _ => rfl, fun {l k} f => ?_⟩
    filter_upwards [hu, (WheelLaw.licit b ok).inside] with i u inside j
    let F := x.atlas.frame i j
    let G := (x.dye (pastels M R) q).atlas.frame i j
    have e : F.clone (R i) = G :=
      congrArg (Atlas.Frame.mk (.unit ..)) (funext fun a =>
        frame (x a i) ((p a).net.select i j) u ((inside j).axis a))
    exact arrow F G u (inside j) e rfl (x := l.level) (y := k.level) f

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

