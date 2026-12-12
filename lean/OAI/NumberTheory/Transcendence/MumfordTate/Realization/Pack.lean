module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CellCoprod
public import OAI.NumberTheory.Transcendence.Geo.An.Coprod
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.PeelCoh

/-!
# Packing a cell supported in one degree

The sum of terms has the cohomology of a single SFT scheme,
namely the disjoint union of terms.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

variable {S : Scheme.{0}} (A : Cell (SFT S)) {n : ℤ} (h : ∀ i, A.deg i = n)

include h

lemma d_zero_of_const (i j) : A.d i j = 0 :=
  A.d_deg i j (by rw [h, h]; omega)

/-- On a cell supported in degree n, map to disjoint union. -/
def pack (h : ∀ i, A.deg i = n) : A ⟶ (single (∐ A.X)).shift n where
  f i _ := FreeAbelianGroup.of (Sigma.ι A.X i)
  f_deg i _ e := (e (by simp [h])).elim
  comm i j := by simp [A.d_zero_of_const h]

lemma bot_of_const (i) : A.BotDegree i := fun j => by rw [h, h]

variable (s : S.pt ℂ) (R : Type) [CommRing R]
  {i j : ℤ} (e : n + j = i)

lemma pull_pack (u : A.ι) (x) :
    (single (A.X u)).shiftS (SFT.anFunctor s) R (show A.deg u + j = i by rw [h, e])
      (pullS _ R i (A.botIncl u (A.bot_of_const h u))
        (pullS _ R i (A.pack h) x)) =
    pullS _ R j (singleMap (Sigma.ι A.X u))
      ((single (∐ A.X)).shiftS (SFT.anFunctor s) R e x) := by
  obtain rfl : A.deg u = n := h u
  have ef : A.botIncl u (A.bot_of_const h u) ≫ A.pack h =
      shiftMap (singleMap (Sigma.ι A.X u)) (A.deg u) := by
    ext
    simp [comp_f, pack]
  rw [← pullS_comp_apply, ef, shiftS_pullS]

open Function in
lemma bijective_pull_pack (i : ℤ) :
    Bijective (pullS (SFT.anFunctor s) R i (A.pack h)) := by
  let j := i - n
  have e : n + j = i := add_sub_cancel _ _
  let F := SFT.anFunctor s
  let bot (x : A.HS F R i) (u : A.ι) :=
    (single (A.X u)).shiftS F R (show A.deg u + j = i by rw [h, e])
      (pullS F R i (A.botIncl u (A.bot_of_const h u)) x)
  have hb : Injective bot := by
    intro x y hxy
    refine sub_eq_zero.mp (zero_of_pull_botIncl _ (A.bot_of_const h) _ ?_)
    intro u
    change pullS F R i (A.botIncl u (A.bot_of_const h u)) (x-y) = 0
    rw [map_sub, sub_eq_zero]
    exact ((single (A.X u)).shiftS F R _).injective (congrFun hxy u)
  have he : bot ∘ pullS F R i (A.pack h) =
      (fun x u => pullS F R j (singleMap (Sigma.ι A.X u)) x) ∘
        (single (∐ A.X)).shiftS F R e :=
    funext fun x => funext fun u => A.pull_pack h s R e u x
  have hc : Bijective (bot ∘ pullS F R i (A.pack h)) := by
    rw [he]
    exact (bijective_pullS_single_of_sigma R F _ (SFT.sigmaPtHomeo A.X s).isHomeomorph j).comp
      ((single (∐ A.X)).shiftS F R e).bijective
  refine ⟨hc.1.of_comp, fun y => ?_⟩
  obtain ⟨x,hx⟩ := hc.2 (bot y)
  exact ⟨x,hb hx⟩

end OAI.NumberTheory.Transcendence.Cell
