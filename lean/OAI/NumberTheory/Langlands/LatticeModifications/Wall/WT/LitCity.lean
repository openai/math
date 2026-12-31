module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post

/-!
# Lighting a city
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT

open AG Mint Filter Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ α I : Type} [Preorder I] {T : Node.Tower R.k I}

structure LitCity (A : Ordnance S) (α : Type) (C : City S σ T) where
  soon (a) : Filter (C.cells a)
  U (a : I) : Subgroup R.JAll
  O : Set R.JAll
  sectors : Finset ℤ
  read {a} (i : C.cells a) : A.D.Dye α → A.Call → VDivR (C.q i).M.param →ₗ[ℝ] ℝ
  book {a} (i : C.cells a) : A.D.Dye α → A.Booking (C.q i)

namespace LitCity

variable {C : City S σ T} (L : LitCity A α C)

@[instance_reducible] def post (a) : Post A σ α (T.obj a) where
  cells := C.cells a
  soon := L.soon a
  q := C.q
  win := C.win
  U := L.U a
  O := L.O
  sectors := L.sectors
  read := L.read
  book := L.book

structure Valid [Finite σ] (b : A.ChartBook σ) : Prop where
  post (a) : (L.post a).Valid b
  anti : Antitone L.U
  hears {a c : I} {i : C.cells a} {j : C.cells c} (m : C.Move i j) :
    (L.post a).Hears (L.post c) i j Eq
      (fun x y => y.Reads 1 0 some x (L.U a)) m.ref.toMap
  books {a c : I} {i : C.cells a} {j : C.cells c} (m : C.Move i j) :
    (L.post a).Books (L.post c) i j
      (fun x y => y.Reads 1 0 some x (L.U a)) m.ref.toMap

end LitCity
end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
