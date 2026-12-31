module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Trim
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Delivery

/-!
# Pose span
-/

@[expose] public noncomputable section
open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Supply Travel
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {D : Depot K}
variable {I : Type} {U : UFrame I} {β : TempoBand U} {S T : Theme I}
variable {x : Years K S} {p : x.Buttons} {y : Years K T} {q : y.Buttons}
  {s : ℕ → ℕ} {g F : Face} {A : S.Patch} {B B' : T.Patch}


lemma Years.Ground.incl_id {i} (h : x.Ground β p s A g F) (l : D.BasicLaw)
    (hi : A.Fits β g F i) :
    D.incl U x g i.data i.data = 𝟙 _ := by
  have a := (h.grown hi).refl
  have b := h.age (h.over hi) hi.works h.ne (by
    intro k hk
    rw [Finset.mem_singleton] at hk
    exact hk.symm ▸ hi.pal.1)
  have := l.base.incl_iso a b b (Finset.Subset.refl _) ⟨_, Finset.mem_singleton_self _, by
    simp⟩
  rw [← cancel_epi (D.incl U x g i.data i.data), Category.comp_id]
  exact l.base.incl_comp a a

lemma Shift.Delivers.incl_id {J : Type} {V : UFrame J} {b : U.Branch V} {R : Theme J}
    {z : Years K R} {e : z.Buttons} {k : Shift x b z} {C : R.Patch} {i j u}
    (l : D.BasicLaw) (h : k.Delivers p e s C g F i j u) :
    D.incl U x g i.data i.data = 𝟙 _ := by
  obtain ⟨_, _, _, _, c, r, _⟩ := h
  exact c.left.incl_id l r.fits

namespace Yard

variable [Theme.GrowLaw] [CableKit] {w w' : S.Records → T.Records} {j : S.Pad U} {r : ℝ}
variable {J : Type} {V : UFrame J} {b : V.Branch U} {R : Theme J} {z : Years K R}
  {e : z.Buttons} {k : Shift z b y}
variable {i : R.Pad V} {m : S.Records} {u v : ℝ}

theorem span (h : Yard x y β p q s A B B' g F w w' r) (l : D.Law)
    (hi : A.Fits β g F (i.roll b m))
    (f : k.Links i.data (w m)) (f' : k.Links i.data (w' m))
    (hj : A.Fits β g F j)
    (d : k.Delivers e q s B g F i (drawn w j) u)
    (d' : k.Delivers e q s B' g F i (drawn w' j) v) :
    D.dispatch k B g F i (drawn w j) ≫ D.incl U y g (w j.data) (w' j.data) =
      D.dispatch k B' g F i (drawn w' j) := by
  have a : k.Boarded B i (w m) := ⟨(h.left.fits hi).works, f⟩
  have a' : k.Boarded B' i (w' m) := ⟨(h.right.fits hi).works, f'⟩
  rw [d.eq l a, d'.eq l a']
  have c := l.air.incl (d.air a) (d'.air a') d.src.refl (h.incl hi)
  have s := c.vert_comp (h.trim l.toBasicLaw hi hj d.wall.choose_spec.le).flip
  rw [d.incl_id l.toBasicLaw] at s
  simpa only [Category.id_comp] using s.w.symm

end Yard
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
