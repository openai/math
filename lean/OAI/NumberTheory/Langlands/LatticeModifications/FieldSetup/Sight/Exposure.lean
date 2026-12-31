module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight.ArcPose
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Twist

/-!
# Exact pose criterion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight

open Matrix Coil Digit

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {a : S.QuakeShape} {s : Bool} {p : Nat.Primes} {d : S.Dial}
  (m : Mosaic (a.arr s).word) (l : m.Levels) {D : Type} [CommRing D] (δ : m.Bases D)

private lemma read_eq {u : ℝ} {z z'}
    (h : Cursor.Read (a.arr s) p d u z) (h' : Cursor.Read (a.arr s) p d u z')
    {T : Type} (f : Cursor.Loc (a.arr s) → T)
    (hf : ∀ i j, f (i,0,0) = f (j,Fin.last _,Fin.last _)) :
    f z = f z' := by
  rcases z with ⟨i,x,y⟩; rcases z' with ⟨j,r,t⟩
  obtain ⟨hx,hy⟩ := h; obtain ⟨hr,ht⟩ := h'; dsimp only at *
  rcases lt_trichotomy i j with hij|rfl|hji
  · obtain ⟨rfl,rfl⟩ := hx.eq_zero_last hr hij
    obtain ⟨rfl,rfl⟩ := hy.eq_zero_last ht hij
    exact hf ..
  · rw [hx.uniq hr,hy.uniq ht]
  · obtain ⟨rfl,rfl⟩ := hr.eq_zero_last hx hji
    obtain ⟨rfl,rfl⟩ := ht.eq_zero_last hy hji
    exact (hf ..).symm

variable (φ : D →+* FrameC p) {L : S.Scope p}

def Aligned (X : L.Plate a s) : Prop :=
  X.z = (fun _ => (beta p).z) ∧
    ∃ g : S.Rows (FrameC p),
      L.combine (g,g) = (Fr.rat X.mainRat)⁻¹ ∧
      ∀ v, X.vertex v = g * vertexPose a s m l δ φ (beta p).z v

variable {m l δ φ} {X : L.Plate a s} {hi : ℝ}

lemma Aligned.frame (hx : Aligned m l δ φ X) (h : Cut a s p d hi)
    (u : ℝ) (k : ℤ) (hk : after p shutter u = k) :
    X.mainM d u = twist p k (arc a s d m l δ φ L (u+k*logP p)) := by
  let v := vertexPose a s m l δ φ (beta p).z
  rcases hx with ⟨hz,g,hg,hv⟩
  have he (z : Cursor.Loc (a.arr s)) :
      Fr.rat X.mainRat * X.mainAt z = twist p z.1 (L.combine (v z.2.1,v z.2.2)) := by
    have : (X.vertex z.2.1,X.vertex z.2.2) = (g,g)*(v z.2.1,v z.2.2) := Prod.ext (hv _) (hv _)
    rw [Scope.Plate.mainAt,this,map_mul,hg,map_mul,map_inv,twist_rat,mul_inv_cancel_left]
  let z := (k,pair a s d (u+k*logP p))
  have ht : Cursor.Read (a.arr s) p d u z :=
    ⟨h.at_vertex h.std_timed _ _ hk,h.at_vertex h.dual_timed _ _ hk⟩
  rw [Scope.Plate.mainM,arc,map_mul,twist_scalar,hz,h.main_eq _ _ hk,
    ← GeneralLinearGroup.scalar_commute,mul_assoc,he]
  congr 1
  refine read_eq (h.read u) ht (fun z => twist p z.1 (L.combine (v z.2.1,v z.2.2))) ?_
  have h0 : (v 0,v 0) = 1 := Prod.ext (m.face_zero ..) (m.face_zero ..)
  have h1 : (v (Fin.last _),v (Fin.last _)) = 1 := Prod.ext (m.face_last ..) (m.face_last ..)
  intro i j; dsimp only
  rw [h0,h1,map_one,map_one,map_one]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight
