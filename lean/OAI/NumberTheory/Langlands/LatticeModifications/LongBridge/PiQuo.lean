module

public import OAI.NumberTheory.Langlands.Serre.Desc
public import OAI.NumberTheory.Langlands.PiAbel

/-! Cartesian products of Serre quotients. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace PiQuo

variable {I : Type*} {C : I → Ac} [∀ i, Abel (C i)] (S : ∀ i, Serre (C i))

def kernel : Serre (Ac.pi C) where
  null X := ∀ i, (S i).null (X i)
  zero i := (S i).zero
  exact {_ _ _ _ _} h :=
    (forall_congr' fun i => (S i).exact ((ShortExactA.pi_iff ..).mp h i)).trans forall_and

variable {S} (Q : ∀ i, (S i).Quo)

abbrev target := Ac.pi (fun i => (Q i).cat)
abbrev F := AF.piMap fun i => (Q i).F

def data : Serre.Data (Ac.pi C) where
  Hom X Y := Mor (F Q X) (F Q Y)
  seq := Mor.seq
  map := (F Q).map
  map_seq := (F Q).map_seq
  map_add := (F Q).map_add
  id_seq := Mor.aid_seq
  seq_id := Mor.seq_aid
  seq_assoc := Mor.seq_assoc
  add_seq := Mor.add_seq
  seq_add := Mor.seq_add

def quo : (kernel S).Quo where
  data := data Q
  abelCat' := inferInstanceAs (Abel (target Q))
  exact' := AF.piMap_exact (fun i => (Q i).exact)
  null_iff' X := by
    change _ ↔ aid (F Q X) = 0
    exact ⟨fun h => Mor.pi_ext fun i => ((Q i).null_iff (X i)).mp (h i),
      fun h i => ((Q i).null_iff (X i)).mpr (congrArg (Mor.coord · i) h)⟩
  roof' := by
    intro X Y g
    change Mor (F Q X) (F Q Y) at g
    choose W s f h e using fun i => (Q i).roof' (g.coord i)
    let p := (F Q).map (Ac.piMor (X := W) (Y := X) s)
    exact ⟨W, Ac.piMor s, Ac.piMor f,
      ⟨p.monic_pi_iff.mpr fun i => (h i).1, p.epic_pi_iff.mpr fun i => (h i).2⟩,
      show p ≫ₐ g = (F Q).map (Ac.piMor (Y := Y) f) from Mor.pi_ext e⟩

variable {D : Ac} [Abel D] (H : AF (Ac.pi C) D) (e : H.Exact)
    (h : ∀ X, (kernel S).null X → IsZeroA (H X))

def desc : AF (target Q) D :=
  (quo Q).desc H (Serre.inverts e h)

lemma desc_exact : (desc Q H e h).Exact :=
  (quo Q).desc_exact _ _ e

lemma desc_map {X Y : Ac.pi C} (f : Mor X Y) :
    (desc Q H e h).map ((F Q).map f) = H.map f :=
  (quo Q).desc_map ..

end PiQuo

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
