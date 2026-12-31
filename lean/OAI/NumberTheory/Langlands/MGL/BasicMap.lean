module

public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic

/-!
# Entrywise maps

`MGL.map` is a reexport of `Matrix.GeneralLinearGroup.map`; see
`Matrix.GeneralLinearGroup.map_det`, `map_scalar`, `map_apply` there.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

lemma map_injective (hf : Function.Injective f) :
    Function.Injective (map (n := Fin n) f) := by
  intro g h e
  ext i j
  exact hf (congrArg (fun x => x.val i j) e)

lemma val_map (g : MGL n R) : (map f g).val = g.val.map f := rfl

lemma map_diag (a : Fin n → Rˣ) :
    map f (diag a) = diag fun i => Units.map f (a i) := by
  ext i j
  simp [Matrix.diagonal_apply]
  split <;> simp

lemma map_root {i j : Fin n} (h : i ≠ j) (x : R) :
    map f (root h x) = root h (f x) := by
  apply Units.ext
  rw [val_map, val_root, val_root]
  simp [Matrix.transvection, Matrix.map_add, Matrix.map_one, Matrix.map_single]

lemma map_weyl (w : Equiv.Perm (Fin n)) : map f (weyl R w) = weyl S w := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, weyl_apply, weyl_apply]
  split <;> simp

lemma map_long : map f (long n R) = long n S :=
  map_weyl ..

lemma map_transpose (g : MGL n R) : map f (transpose g) = transpose (map f g) := rfl

lemma map_contragredient (g : MGL n R) :
    map f (contragredient g) = contragredient (map f g) := rfl

lemma map_eLast (i : Fin n) : f (eLast n R i) = eLast n S i := by
  rw [eLast_apply, eLast_apply]
  split <;> simp

lemma lastRow_map (g : MGL n R) :
    lastRow (map f g) = fun i => f (lastRow g i) := by
  funext i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => simp

lemma map_mem_mirab {g : MGL n R} (hg : g ∈ mirab n R) :
    map f g ∈ mirab n S := by
  rw [mem_mirab, lastRow_map, mem_mirab.mp hg]
  exact funext (map_eLast f)

lemma map_mem_mirab_iff (hf : Function.Injective f) (g : MGL n R) :
    map f g ∈ mirab n S ↔ g ∈ mirab n R := by
  refine ⟨?_, map_mem_mirab f⟩
  rw [mem_mirab, mem_mirab, lastRow_map]
  exact fun h => funext fun i => hf ((congrFun h i).trans (map_eLast f i).symm)

/-- Entrywise map of mirabolic subgroups. -/
def mirabMap : mirab n R →* mirab n S :=
  ((map f).comp (mirab n R).subtype).codRestrict _ fun g => map_mem_mirab f g.2

@[simp]
lemma coe_mirabMap (g : mirab n R) :
    (mirabMap f g).1 = map f g.1 := rfl

end OAI.NumberTheory.Langlands.MGL
