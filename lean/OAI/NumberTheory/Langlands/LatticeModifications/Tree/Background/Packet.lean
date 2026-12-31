module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background.Boxes
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TesterCore
import OAI.NumberTheory.Langlands.MassSplit
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Cost at arbitrary packets
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background

open _root_.CategoryTheory Limits

variable {C : TriCat.{0}} {P : Price C} {X Y Z : C} {c : ℝ}

private theorem Cheaper.retract (h : Cheaper P Y Z c) (r : Retract X Y) :
    Cheaper P X Z c := by
  refine ⟨?_, ?_, (P.mass_le_of_retract r).trans h.mass⟩
  · intro p hz x hx
    apply P.high_of_orth
    intro B l f
    simpa using congrArg (r.i ≫ ·) (P.orth (h.ge hz hx) l (r.r ≫ f))
  · intro p hz
    apply P.low_of_orth
    intro B l f
    simpa using congrArg (· ≫ r.r) (P.orth l (h.low hz) (f ≫ r.i))

lemma Cheaper.iso (h : Cheaper P Y Z c) (i : Z ≅ X) : Cheaper P Y X c :=
  ⟨fun hz => h.ge (fun _ hp => P.high_iso (hz hp) i.symm),
   fun hz => h.low (P.low_iso hz i.symm),
   by rw [← P.mass_iso i]; exact h.mass⟩

lemma Cheaper.preIso (h : Cheaper P Y Z c) (i : X ≅ Y) : Cheaper P X Z c :=
  h.retract ⟨i.hom, i.inv, i.hom_inv_id⟩

variable {ι : Type} {S : Test ι} {a b : S.Packet} {n : ℕ}

private theorem packet_exact (r : S.Ranked)
    (l : S.label a = S.label b) (u : S.rank b = 1)
    (e : S.rank a = n) {F : S.T.triCat ⥤ C} (f : TriCat.Exact F) :
    Cheaper P (F.obj (S.gen.obj a)) (F.obj (S.gen.obj b)) n := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.cast_zero] at e ⊢
    have z := f.isZero (r.zero e)
    exact ⟨fun _ => P.high_ge (P.high_zero _ z),
      fun _ => P.low_zero _ z, by rw [P.mass_of_isZero z, zero_mul]⟩
  | succ n ih =>
    obtain ⟨x, lx, ex⟩ := r.realize (S.label a) n (Nat.cast_nonneg _)
    obtain ⟨i⟩ := r.split lx.symm l (by rw [e, ex, u, Nat.cast_succ])
    have t := (S.T.triCat.biprod_tri (S.gen.obj x) (S.gen.obj b)).ext
    have t' := (t.of_iso (.refl _) i.symm (.refl _)).map f
    have h := ih (lx.trans l) ex
    refine ⟨fun hx => P.ge_ext t' (h.ge hx) hx,
      fun hx => P.low_ext t' (h.low hx) hx, (P.mass_triangle t').trans ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul]
    gcongr
    exact h.mass

theorem packet (r : S.Ranked)
    (l : S.label a = S.label b) (u : S.rank b = 1)
    (e : S.rank a ≤ n) {F : S.T.triCat ⥤ C} (f : TriCat.Exact F) :
    Cheaper P (F.obj (S.gen.obj a)) (F.obj (S.gen.obj b)) n := by
  obtain ⟨x, lx, ex⟩ := r.realize (S.label a) n (Nat.cast_nonneg _)
  obtain ⟨y, ly, ey⟩ := r.realize (S.label x) _ (sub_nonneg.mpr e)
  obtain ⟨i⟩ := r.split lx ly.symm (by rw [ex, ey, add_sub_cancel])
  let k : Retract (S.gen.obj a) (S.gen.obj x) := ⟨biprod.inl ≫ i.inv, i.hom ≫ biprod.fst, by simp⟩
  exact (packet_exact r (lx.trans l) u ex f).retract (k.map F)

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background
