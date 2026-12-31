module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Pad
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.Air.AirPacked

/-!
# Low cokernels in fog

Recognition of a raw low cokernel uses positivity and acceptance in
fog; neither condition needs to hold at the raw level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open DG Gauge _root_.CategoryTheory
open scoped Ac

variable {I : Type} {g : Gauge I} {C : I → DGCat.{0}} [∀ i, Stable (C i)] {P : BUP.Prices C}

namespace Gauge.Air

variable (X Y : g.Air P) (f : ∀ i, Mor (X.component i) (Y.component i))

def cone : g.Air P :=
  ⟨_, X.band.right Y.band (fun i => ((C i).triCat.coneObj_tri (f i).untri).choose_spec.ext)⟩

abbrev low := (X.cone Y f).lower (1/2)

abbrev high := (X.cone Y f).upper (1/2)

/-- Both gap losses vanish. -/
def Clears : Prop :=
  g.bar (fun i => (P i).mass ((P i).upper (1/8) ((X.low Y f).1 i))) = 0 ∧
  g.bar (fun i => (P i).mass ((P i).lower (7/8) ((X.high Y f).1 i))) = 0

end Gauge.Air

namespace Scope

variable [Serre.Available.{0}]
  {E : I → Ac.{0}} [∀ i, Abel (E i)] [∀ i, Measured (E i)]
  {s : Format} {R : ∀ i, Screen s (C i).triCat (E i)} (S : Scope g P R)

structure Cleared (X Y : g.Air P) (f : ∀ i, Mor (X.component i) (Y.component i)) :
    Prop where
  low : S.screen.Pos (X.low Y f).z
  high : S.screen.Up 1 (X.high Y f).z
  clears : X.Clears Y f
  coker {q} : (∀ i, IsLow (P i) (f i) (q i)) →
    S.screen.grid.Coker (X.arrow Y f) (Y.arrow (X.low Y f) q)

namespace Sound

variable {S} (h : S.Sound) [BUP.Law]
include h

lemma tail (X : g.Air P) (u : S.screen.Up 1 X.z) :
    g.bar (fun i => (P i).mass ((P i).lower (7/8) (X.1 i))) = 0 := by
  obtain ⟨a,b⟩ := h.cut (X.upper (7/8)) X (X.lower (7/8)) (a := 7/8)
    ⟨by norm_num, by norm_num⟩ (fun i => (P i).cut ..) u.ready
  exact (X.lower _).isZero.mp ((h.sees.tight (X.cut _) a b).2 u)

theorem cleared (X Y : g.Air P) (f : ∀ i, Mor (X.component i) (Y.component i))
    (a : S.screen.Pos X.z) (b : S.screen.Pos Y.z)
    (r : S.screen.grid.Accepts (X.arrow Y f)) : S.Cleared X Y f := by
  let Z := X.cone Y f
  have d : S.screen.Ready Z.z := by
    choose k t using fun i => (C i).triCat.coneObj_tri (f i).untri
    exact h.sees.co.ready (X.tri Y Z _ k (.of_forall t)) a b r
  obtain ⟨u,l⟩ := h.cut (Z.upper (1/2)) Z (Z.lower (1/2)) (a := 1/2)
    ⟨by norm_num,by norm_num⟩ (fun i => (P i).cut ..) d
  refine ⟨l,u,⟨(h.tails _ l).1,h.tail _ u⟩,?_⟩
  intro q hq
  unfold IsLow at hq
  dsimp only at hq
  choose p j k t v e using hq
  have m : Y.arrow (X.low Y f) q =
      (g.world P).packMor (Y.map Z p ≫ Z.map (Z.lower (1/2)) k) := by
    erw [← Air.map_comp]
    exact Y.map_congr _ (.of_forall e)
  rw [m]
  exact h.sees.co.coker (X.tri Y Z _ p (.of_forall t))
    ((Z.upper _).tri Z (Z.lower _) j k (.of_forall v)) a b u l

end Sound
end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
