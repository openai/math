module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Inlet

/-!
# Periodic images in a bounded cut system

Here "split" is about **factorization** of differentials as quotients
then subobjects (witnessed by triangles). Not a retract assertion.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open CategoryTheory

def Split (C : TriCat.{0}) {X Y : C} (d : X ⟶ Y) (e : Y ⟶ X) :=
  ∃ S T, ∃ i : S ⟶ X, ∃ p : X ⟶ T, ∃ j : T ⟶ Y, ∃ q : Y ⟶ S,
    C.tri i p ∧ C.tri j q ∧ p ≫ j = d ∧ q ≫ i = e

variable {C : TriCat.{0}} {X Y X' Y' S T S' T' : C}

theorem Split.swap {d : X ⟶ Y} {e : Y ⟶ X} (s : Split C d e) : Split C e d :=
  let ⟨_,_,_,_,_,_,t,u,a,b⟩ := s
  ⟨_,_,_,_,_,_,u,t,b,a⟩

theorem split_transport (f : X ≅ X') (g : Y ≅ Y')
    {d : X ⟶ Y} {e : Y ⟶ X} {d' : X' ⟶ Y'} {e' : Y' ⟶ X'}
    (sq : d ≫ g.hom = f.hom ≫ d') (sq' : e ≫ f.hom = g.hom ≫ e')
    (h : Split C d' e') : Split C d e := by
  obtain ⟨_,_,i,p,j,q,t,u,rfl,rfl⟩ := h
  refine ⟨_,_, i ≫ f.inv, f.hom ≫ p, j ≫ g.inv, g.hom ≫ q,
    t.of_iso (.refl _) f.symm (.refl _), u.of_iso (.refl _) g.symm (.refl _), ?_, ?_⟩
  · apply (cancel_mono g.hom).mp
    simpa using sq.symm
  · apply (cancel_mono f.hom).mp
    simpa using sq'.symm

variable (P : Cuts C)

/-- Periodic halves inherit bounds. -/
theorem period_range {a b : ℝ} (t : C.ext S X T) (u : C.ext T Y S)
    (h : P.Ioc a b X) (k : P.Ioc a b Y) :
    P.Ioc a b S ∧ P.Ioc a b T := by
  -- If all bounds can be met up to n, improve them simultaneously.
  let R (n : ℝ) := P.Ioc (a-n) (b+n) S ∧ P.Ioc (a-n) (b+n) T
  suffices step : ∀ n : ℕ, R n → R 0 by
    obtain ⟨c,d,hS⟩ := P.bounded S
    obtain ⟨c',d',hT⟩ := P.bounded T
    obtain ⟨n,z⟩ := exists_nat_gt (max (max (a-c) (d-b)) (max (a-c') (d'-b)))
    simp only [max_lt_iff] at z
    simpa [R] using step n
      ⟨⟨P.high_mono hS.1 (by linarith), P.low_mono hS.2 (by linarith)⟩,
       P.high_mono hT.1 (by linarith), P.low_mono hT.2 (by linarith)⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    rintro ⟨s,v⟩
    refine ih ⟨⟨P.high_right u (P.high_mono k.1 ?_) v.1 ?_,
      P.low_left t (P.low_mono h.2 ?_) v.2 ?_⟩,
      P.high_right t (P.high_mono h.1 ?_) s.1 ?_,
      P.low_left u (P.low_mono k.2 ?_) s.2 ?_⟩ <;> linarith

variable {a : ℝ} {i : S ⟶ X} {p : X ⟶ T} {j : T ⟶ Y} {q : Y ⟶ S}
  {i' : S' ⟶ X} {p' : X ⟶ T'} {j' : T' ⟶ Y} {q' : Y ⟶ S'}

/-- Factorization uniqueness step in a heart: for two factorizations
epi-then-mono, one image is contained in the other. -/
theorem period_fac (u : C.tri j q) (t' : C.tri i' p')
    (h : P.Ioc a (a+1) T) (k : P.Ioc a (a+1) T')
    (e : q ≫ i = q' ≫ i') :
    ∃ f : S ⟶ S', f ≫ i' = i := by
  apply t'.lift
  apply P.desc_ext u h.1 k.2
  rw [←Category.assoc, e, Category.assoc, t'.comp, Limits.comp_zero, Limits.comp_zero]

/-- Periodic images are unique in a heart. -/
theorem period_same (t : C.tri i p) (u : C.tri j q) (t' : C.tri i' p') (u' : C.tri j' q')
    (h : P.Ioc a (a+1) X) (k : P.Ioc a (a+1) Y)
    (e : q ≫ i = q' ≫ i') :
    Oriel.Same i i' := by
  obtain ⟨s,v⟩ := period_range P t.ext u.ext h k
  obtain ⟨s',v'⟩ := period_range P t'.ext u'.ext h k
  obtain ⟨f,hf⟩ := period_fac P u t' v v' e
  obtain ⟨g,hg⟩ := period_fac P u' t v' v e.symm
  exact ⟨⟨f,g,
    P.lift_ext t v.2 s.1 (by rw [Category.assoc,hg,hf,Category.id_comp]),
    P.lift_ext t' v'.2 s'.1 (by rw [Category.assoc,hf,hg,Category.id_comp])⟩, hf.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
