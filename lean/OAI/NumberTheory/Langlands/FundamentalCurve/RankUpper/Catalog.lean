module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.Graded
import OAI.NumberTheory.Langlands.AFExact

/-! # The universal market -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper

open ED

section Lift

variable {C : Ac} {T : Target C} (R : T.Realization)

private def copiesIso (X : C) : (n : ℕ) → IsoA (copies (R.j X) n) (R.j (copies X n))
  | 0 => R.j.zeroIso.symm
  | n+1 => (bip.iso (.refl _) (copiesIso X n)).trans (R.j.bipIso ..).symm

private theorem liftSlice {X Y Z : C} (s : Slice (R.j Y) (R.j X) (R.j Z))
    {l} (g : Filtration T Y l) : Filtration T X (Z :: l) := by
  obtain ⟨i,p,s⟩ := s
  obtain ⟨_,rfl⟩ := (R.bijective _ _).2 i
  obtain ⟨_,rfl⟩ := (R.bijective _ _).2 p
  exact .cons ((R.short_iff ..).mpr s) g

private theorem extensible
    (h : ∀ {X Y : C} {Z}, Slice (R.j X) Z (R.j Y) → ∃ A, Nonempty (IsoA (R.j A) Z))
    {X} {l : List C} (g : Graded X (l.map R.j)) : ∃ A, Nonempty (IsoA (R.j A) X) := by
  induction l generalizing X with
  | nil =>
    cases g; rename_i hx
    exact ⟨0, ⟨R.j.zeroIso.trans hx.isoZero.symm⟩⟩
  | cons x l ih =>
    cases g; rename_i s g
    obtain ⟨_,⟨e⟩⟩ := ih g
    exact h (s.iso e.symm (.refl _) (.refl _))

theorem graded_lift {X} {l : List C} (g : Graded (R.j X) (l.map R.j)) :
    Filtration T X l := by
  induction l generalizing X with
  | nil =>
    cases g; rename_i hx
    exact .nil ((R.bijective X X).1 (by simpa [IsZeroA] using hx))
  | cons x l ih =>
    cases g; rename_i Y s g
    have : ∃ A, Nonempty (IsoA (R.j A) Y) := by
      rcases R.ext_or_ker with h|h
      · apply extensible R _ g
        rintro _ _ _ ⟨_,_,t⟩
        exact h _ _ t
      · obtain ⟨_,_,s⟩ := s
        exact h _ _ s.monic s.exact
    obtain ⟨_,⟨e⟩⟩ := this
    exact liftSlice R (s.iso e.symm (.refl _) (.refl _)) (ih (g.iso e.symm))

end Lift

variable [Division] {d : Type} [Fintype d]

structure Site (d : Type) [Fintype d] where
  C : Ac.{0}
  T : Target C
  A : Diagram d C
  eff : T.Effective
  pencil : IsPencil T Set.univ A
  R : T.Realization

def Site.F (s : Site d) : Diagram d s.R.cat := s.A.post s.R.j

def catalog : Market (Width d) where
  run l := ∃ n, ∀ s : Site d, Graded (copies (s.F 0) n) (l.map (packet s.F))
  nil := ⟨0, fun _ => .nil (.zero _)⟩
  merge := by
    rintro x y z ⟨m,h⟩ ⟨n,k⟩ e
    exact ⟨n+m, fun s => ((h s).merge (k s) e).iso (copiesAdd ..)⟩

theorem catalog_start : catalog.run [[(0 : Width d)]] :=
  ⟨1, fun _ => .one _⟩

theorem catalog_move {p x : List (Width d)}
    (h : ∀ s : Site d, Graded (packet s.F p) (x.map s.F)) : catalog.Move p x := by
  rintro l r ⟨n,g⟩
  refine ⟨n, fun s => ?_⟩
  have k := g s
  simp only [singles, List.map_append, List.map_cons, List.map_map, List.append_assoc] at k ⊢
  exact k.refine ((h s).changeGrades (fun _ => (rightZero _).symm))

theorem catalog_test {x : List (Width d)} (h : catalog.run (singles x)) : Universal x := by
  obtain ⟨n,g⟩ := h
  refine ⟨n, ?_⟩
  intro C T A eff pencil
  obtain ⟨R⟩ := eff.realization
  apply graded_lift R
  have s := (g ⟨C,T,A,eff,pencil,R⟩).iso (copiesIso R (A 0) n)
  simp only [singles, List.map_map] at s ⊢
  exact s.changeGrades (fun _ => rightZero _)

end OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper
