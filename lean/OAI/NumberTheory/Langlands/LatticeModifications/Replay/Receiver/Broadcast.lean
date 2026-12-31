module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Receiver
import OAI.NumberTheory.Langlands.Price.Hrank
import OAI.NumberTheory.Langlands.Length.LengthPrecomp

/-! # Playing arrows and ranks -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]

namespace Receiver

variable (r : Receiver F D)

lemma g_exact : r.G.Exact := fun _ _ _ _ _ s => r.d.exact (r.b.exact _ s)

lemma volume (X) : len D (r.G X) = lengthR R X :=
  (r.d.amount _).trans (r.b.rank ..)

lemma volume_hit (X) : len D (r.hit X) = (R.Q 0).r R.f X :=
  (r.volume _).trans ((R.Q 0).sine_H ..)

variable {U V W : (R.X 0).Act}

lemma loudness (f : U ⟶ V) :
    (len D).rk (r.play f) = (R.Q 0).rk R.f f :=
  ((len D).precomp_rk r.g_exact _).symm.trans
    ((r.volume _).trans ((R.Q 0).sine_rk_Hmap ..))

@[simp] lemma play_comp (f : U ⟶ V) (g : V ⟶ W) :
    r.play (f ≫ g) = r.play f ≫ₐ r.play g := by rw [play,Cuts.Hmap_comp,AF.map_seq]; rfl

@[simp] lemma play_id (X) : r.play (𝟙 X) = aid _ := by simp [play]

@[simp] lemma play_zero : r.play (0 : U ⟶ V) = 0 := by simp [play]

lemma play_add (f g : U ⟶ V) : r.play (f+g) = r.play f + r.play g := by
  rw [play,Cuts.Hmap_add,AF.map_add]; rfl

lemma play_sub (f g : U ⟶ V) : r.play (f-g) = r.play f - r.play g :=
  eq_sub_iff_add_eq.mpr (by rw [← play_add, sub_add_cancel])


lemma play_sum {K : Type} [Fintype K] (f : K → (U ⟶ V)) :
    r.play (∑ i, f i) = ∑ i, r.play (f i) :=
  map_sum (⟨⟨r.play,r.play_zero⟩,r.play_add⟩ : (U ⟶ V) →+ _) f _

end Receiver
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
