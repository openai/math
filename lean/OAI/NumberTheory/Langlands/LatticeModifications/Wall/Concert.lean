module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed.Actor

/-!
# Perturbing meromorphic solutions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Shape _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F} {Q : Osc F}


namespace Scene.MerTune

structure Soft (u : C.MerTune Q) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  close (i) : (u.close i).Pole r
  tail (i j) : ((u i).tail j).Pole r

structure Concert (u : C.MerTune Q) (v : C'.MerTune Q) (d : S.Depths) (e : ℝ) : Prop where
  close (i) : (u.close i).Beat (v.close i) (d i (.inl (Fin.last _)) - e)
  lat (i j) : ((u i).latFrame j).Beat ((v i).latFrame j) (d i (.inl j) - e)
  tail (i j) : ((u i).tail j).Beat ((v i).tail j) (d i ((S.profile i).outIdx j) - e)
  post (i j) : ((u i).post j).Beat ((v i).post j) (d i ((S.profile i).outIdx j) - e)

/-- Some positive agreement through close; enough for rigidity. -/
def Touch (u : C.MerTune Q) (v : C'.MerTune Q) : Prop :=
  ∀ i, ∃ s : ℝ, 0 < s ∧ (u.close i).Beat (v.close i) s

end Scene.MerTune

namespace Shape

structure Matrices.Kick {B : Type} [NormedCommRing B] (x y : S.Matrices B)
    (d : S.Depths) (e : ℝ) : Prop where
  before (i j) : ((x i).before j).Beat ((y i).before j) (d i ((S.profile i).outIdx j) - e)
  last (i) : ((x i).last).Beat ((y i).last) (d i (.inl (Fin.last _)) - e)

structure Pass (S : Shape R) (c : ℝ) : Prop where
  prime : 10*(R.p : ℝ)^2 ≤ c
  size (i j) : 2*((S.profile i).size j : ℝ) ≤ c

lemma exists_pass (S : Shape R) : ∃ c, S.Pass c := by
  obtain ⟨a,ha⟩ := Set.finite_range (fun i : S.Panel =>
    2*((S.profile i.1).size i.2 : ℝ)) |>.bddAbove
  exact ⟨_,le_max_left _ a,fun i j => (ha (Set.mem_range_self ⟨i,j⟩)).trans (le_max_right ..)⟩

end Shape


namespace Scene

structure Window (C C' : Scene S F) (c : ℝ) (d : S.Depths) (r : ℝ) : Prop
    extends S.Pass c where
  native : d.Native
  room (i j) : c*r < d i j
  nonneg : 0 ≤ r
  tag (i j) :
    ‖(C.tag ⟨i,j⟩).mer - (C'.tag ⟨i,j⟩).mer‖ ≤ Real.exp (-d i ((S.profile i).outIdx j))

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roster.p_ge (R : Roster) : 2 ≤ (R.p : ℝ) :=
  by exact_mod_cast Nat.Prime.two_le Fact.out

namespace Window

variable {c r : ℝ} {d : S.Depths} (w : Window C C' c d r)
  {u : C.MerTune Q} {v : C'.MerTune Q}

include w

lemma bound : 10 * (R.p : ℝ)^2 * r ≤ c*r :=
  mul_le_mul_of_nonneg_right w.prime w.nonneg

lemma p_nonneg : 0 ≤ (R.p : ℝ)*r :=
  mul_nonneg (Nat.cast_nonneg _) w.nonneg

lemma le_p : r ≤ (R.p : ℝ)*r :=
  le_mul_of_one_le_left w.nonneg (by linarith [R.p_ge])

lemma p_sq : (R.p : ℝ)*r ≤ (R.p : ℝ)^2*r := by
  simpa only [sq,mul_assoc] using
    mul_le_mul_of_nonneg_left w.le_p (Nat.cast_nonneg R.p : 0 ≤ (R.p : ℝ))

lemma mono {s} (hs : 0 ≤ s) (le : s ≤ r) : Window C C' c d s :=
  {w with nonneg := hs, room := fun i j =>
    (mul_le_mul_of_nonneg_left le (le_trans (by positivity) w.prime)).trans_lt (w.room i j)}

end Window
end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
