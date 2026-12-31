module

public import OAI.NumberTheory.Langlands.MGL.Binary
public import OAI.NumberTheory.Langlands.ParabolicMap

/-! Naturality of the binary embeddings and projections. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.MGL

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
variable {a b m n : ℕ} (h : a + b = n)

theorem map_block₂ (d : MGL a R × MGL b R) :
    map f (block₂ a b h d) = block₂ a b h (map f d.1, map f d.2) := by
  rw [block₂_apply, Blocks.map_block, block₂_apply]
  congr 1
  funext i
  cases i <;> rfl

theorem map_rad₂ (X : Matrix (Fin a) (Fin b) R) :
    map f (rad₂ a b h X) = rad₂ a b h (X.map f) := by
  have e := rad₂_slice h ((Blocks.bin a b h).map_mem_unipotent f (rad₂_mem_unipotent h X))
  rw [Blocks.slice_val_map, slice_rad₂_ur] at e
  exact e.symm

theorem proj₂_parabolicMap (g : (Blocks.bin a b h).parabolic R) :
    proj₂ a b h ((Blocks.bin a b h).parabolicMap f g) =
      (map f (proj₂ a b h g).1, map f (proj₂ a b h g).2) := rfl

theorem map_embedUL (le : m ≤ n) (g : MGL m R) :
    map f (embedUL le g) = embedUL le (map f g) := by
  simpa only [map_one] using! map_block₂ f (Nat.add_sub_of_le le) (g,1)

theorem lastCol_map (g : MGL (n+1) R) :
    lastCol (map f g) = fun i => f (lastCol g i) := rfl

theorem map_column (x : Fin n → R) :
    map f (column x) = column (fun i => f (x i)) := by
  rw [column, map_rad₂]
  rfl

theorem mirabProj_mirabMap (g : mirab (n+1) R) :
    mirabProj (mirabMap f g) = map f (mirabProj g) := rfl

theorem mirabMap_mirabLift (g : MGL n R) :
    mirabMap f (mirabLift g) = mirabLift (map f g) :=
  Subtype.ext (map_embedUL f n.le_succ g)

theorem mirabMap_mirabColumn (x : Multiplicative (Fin n → R)) :
    mirabMap f (mirabColumn x) =
      mirabColumn (.ofAdd fun i => f (x.toAdd i)) :=
  Subtype.ext (map_column f x.toAdd)

end OAI.NumberTheory.Langlands.MGL
