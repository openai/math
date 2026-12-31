module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Reins
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Chip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Broad
import OAI.NumberTheory.Langlands.AG.BranchBasic

/-!
# Label-only probes above level zero
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape
variable {R : Roster} {S S' : Shape R} {D : Setting R}

structure Lantern (R : Roster) where
  Z : Space R.k
  bit : Bool → Z R.home
  split : Function.Injective bit
  chart : Charted Z
  nice ⦃U : Space R.k⦄ ⦃u : U ⟶ Z⦄ : PQPChart u → Etale (u ≫ toPt Z)

attribute [local instance] Shape.atlas_zero_iso

lemma lantern_nonempty (S : Shape R) [ColorAPI R] [ChartedAPI R.k] : Nonempty (Lantern R) := by
  let X := S.atlas (0 : ℕ)
  have : IsIso (toPt X) := S.atlas_zero_iso
  let P := GD.Action.trivial (S.gd (0 : ℕ))
  have g := ColorAPI.clear (Branch.of_isIso _) P
  let x : X R.home := (inv (toPt X)).app ()
  let c (a) : Coloring (𝟙 X) Bool R.home :=
    ⟨x, fun _ _ _ _ => a, fun _ _ _ => .const _, fun _ _ _ _ _ => rfl⟩
  let z (a) := colors.write g.colorable (c a)
  refine ⟨⟨_, z, ?_, (g.colors Bool).chart, ?_⟩⟩
  · intro a b e
    have r : c a = c b := by
      simpa [z] using congrArg colors.read e
    exact congrFun (Coloring.congr r rfl rfl
      (h₁ := X.map_id _) (h₂ := X.map_id _)) ⊥
  · intro U u chart
    have m := ChartedAPI.etale_comp ((g.colors Bool).etale chart)
      (ChartedAPI.etale_isIso (toPt X))
    exact (congrArg Etale (Subsingleton.elim _ _)).mp m

namespace Lantern

variable (L : Lantern R)

lemma constant {A : R.Alg} (x y : S.atlas 0 A) : x = y :=
  ((Space.isIso_iff_bijective _).mp S.atlas_zero_iso A).1 (Subsingleton.elim _ _)

def reed (S : Shape R) : Reed S where
  level := 0
  Y := L.Z
  base := (toPt L.Z ≫ inv (toPt (S.atlas 0)) : _ ⟶ S.atlas 0)
  act := {
    act _ x _ := x
    app_act _ _ _ := rfl
    map_act _ _ _ _ := rfl
    act_one _ := rfl
    act_mul _ _ _ _ _ := rfl }
  e := {
    le := le_rfl
    inputs _ := rfl
    action _ _ _ := constant _ _ }

lemma valid (S : Shape R) [ChartedAPI R.k] : (L.reed S).Valid where
  chart := L.chart
  etale {U u} h := by
    change Etale (u ≫ toPt _ ≫ inv (toPt (S.atlas 0)))
    rw [← Category.assoc]
    exact ChartedAPI.etale_comp (L.nice h) (ChartedAPI.etale_isIso _)

structure Dye (D : Setting R) where
  f : D.Stone → Bool
  cont : Continuous f
  eqv : ∀ (j : R.JAllᵐᵒᵖ) d, f (j • d) = f d

variable (b : Dye D)

def scan (S : Shape R) : Scan D (L.reed S) where
  pick _ d := L.Z.map (fromBase _) (L.bit (b.f d))
  base _ _ := constant _ _
  map g _ d := by
    change L.Z.map g (L.Z.map ..) = _
    rw [← L.Z.map_comp, fromBase_comp]
  reframe _ _ _ _ := rfl
  shift _ _ _ := by rw [b.eqv]
  lc _ y := b.cont.isOpen_preimage {c | L.Z.map (fromBase _) (L.bit c) = y}
    (isOpen_discrete _)

lemma separates (i : Inspector S R.home) {d e}
    (h : (L.scan b S).pick i d = (L.scan b S).pick i e) : b.f d = b.f e := by
  change L.Z.map (fromBase _) _ = L.Z.map _ _ at h
  rw [fromBase_unique (𝟙 R.home), L.Z.map_id, L.Z.map_id] at h
  exact L.split h

lemma cross {A : Space R.k} {G : GD A} {n : ℕ} {r : Reed S}
    (C : Channel G r S' n) (dot : Bows S S') (p : Scan D r)
    (m : r.Map (L.reed S)) (rm : m.Reads p (L.scan b S)) :
    Nonempty (Hoist C dot p (L.scan b S')) := by
  let f : A ⟶ (L.reed S').Y := C.hi ≫ m.f
  have le : ((L.reed S').level : ℕ∞) ≤ n := bot_le
  have eqv : C.Equivariant le f := by
    intro _ x
    let k := C.upper.trans m.eqv.map
    change (C.hi ≫ m.f).app _ = _
    exact (k.src x).symm.trans (k.tgt x)
  refine ⟨⟨le, f, Channel.map eqv, hom_ext (fun _ _ => constant _ _), fun _ => rfl, ?_⟩⟩
  intro _ _ _ _ _ x i j d _ e _
  change m.f.app (C.hi.app x) = _
  rw [e]
  exact rm i d

end Lantern

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
