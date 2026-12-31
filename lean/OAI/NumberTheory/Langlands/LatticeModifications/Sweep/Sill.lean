module

public import OAI.NumberTheory.Langlands.PriceDefs
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Period shortening gives universal cut control
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep
open CategoryTheory

variable {C D : TriCat.{0}} {x y z : C}

/-- The phase bounds on y restrict to x, universally after exact functors.
No norm bound implied. -/
def Sill (x y : C) : Prop :=
  ∀ {D : TriCat.{0}} (P : Cuts D) {F : C ⥤ D}, TriCat.Exact F →
  ∀ {a b}, P.Icc a b (F.obj y) → P.Icc a b (F.obj x)

lemma Sill.iso (i : x ≅ y) : Sill x y := by
  intro D P F _ a b h
  exact ⟨fun _ t => P.high_iso (h.1 t) (F.mapIso i.symm), P.low_iso h.2 (F.mapIso i.symm)⟩

lemma Sill.trans (f : Sill x y) (g : Sill y z) : Sill x z :=
  fun P _ e _ _ h => f P e (g P e h)

lemma Sill.map (h : Sill x y) {F : C ⥤ D} (e : TriCat.Exact F) :
    Sill (F.obj x) (F.obj y) :=
  fun P _ g _ _ t => h P (e.comp g) t

private lemma pair (P : Cuts C) {a b : ℝ}
    (f : C.ext x y z) (g : C.ext z y x)
    (h : P.High a y) (l : P.Low b y) :
    P.High a x ∧ P.Low b x := by
  have sharpen (n : ℕ) (u : P.High (a-n) x) (v : P.Low (b+n) x) :
      P.High a x ∧ P.Low b x := by
    induction n with
    | zero => simp_all
    | succ n ih =>
      have h' : P.High (a-n) z := P.high_right f (P.high_mono h (by linarith)) u
        (by push_cast; linarith)
      have l' : P.Low (b+n) z := P.low_left g (P.low_mono l (by linarith)) v
        (by push_cast; linarith)
      exact ih (P.high_right g (P.high_mono h (by linarith)) h' (by linarith))
        (P.low_left f (P.low_mono l (by linarith)) l' (by linarith))
  obtain ⟨c,d,u,v⟩ := P.bounded x
  obtain ⟨n,hn⟩ := exists_nat_gt (max (a-c) (d-b))
  rw [max_lt_iff] at hn
  exact sharpen n (P.high_mono u (by linarith)) (P.low_mono v (by linarith))

lemma sill_of_period (f : C.ext x y z) (g : C.ext z y x) : Sill x y := by
  intro D P F e a b h
  exact ⟨fun _ lt => (pair P (f.map e) (g.map e) (h.1 lt) h.2).1,
    (pair P (f.map e) (g.map e) (h.1 (sub_one_lt a)) h.2).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
