module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ticket
import OAI.NumberTheory.Langlands.Price.RCost

/-!
# Relaying estimates through displays

Two common specializations:

* Run sweeps with extra spectator data provided forgetting it is
a price display. Just pull all the ports back. A one-step guarantee
therefore need only be proved on the plain slots.
* Between two steps you may make a display change, e.g. widen coefficient
categories. For concrete ports by tests, make sure tests precompose
and you can retain the on-track bound.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot

section

variable {C E : TriCat.{0}} {P : Price C} {Q : Price E} {A B : C} {F : C ⥤ E}

lemma Hits.display {k : ℤ} {q : A ⟶ B} (h : Hits P k q) (d : P.Display Q F)
    {W : E} (i : F.obj B ≅ W) : Hits Q k (F.map q ≫ i.hom) where
  pure := ⟨d.ge_iff.mpr h.pure.1, d.low h.pure.2⟩
  epi := by rw [Q.rk_comp_iso, d.rk, h.epi, ← Q.r_iso _ i, d.r]

lemma display_tail (d : P.Display Q F) (p : ℝ) (A) :
    Q.mass (Q.lower p (F.obj A)) = P.mass (P.lower p A) := by
  rw [Q.mass_iso (d.lower p A).some, d.mass]

lemma miss_display (d : P.Display Q F) (p : ℝ) (f : A ⟶ B) :
    miss Q p (F.map f) = miss P p f := by rw [miss, miss, d.r, d.rk]

lemma miss_square (P : Price C) (p : ℝ) {A' B' : C} {f : A ⟶ B} {f' : A' ⟶ B'}
    {u : A ⟶ A'} {v : B ⟶ B'} [IsIso u] [IsIso v] (sq : f ≫ v = u ≫ f') :
    miss P p f' = miss P p f := by
  rw [miss, miss, P.rk_square p sq, P.r_iso p (asIso v)]

end

variable {X X' Y Y' : RatSlot} {F : X.Act ⥤ X'.Act} {J : Y.Act ⥤ Y'.Act}
  {P : Port X} {P' : Port X'} {R : Port Y} {R' : Port Y'}
  {G : Grid} {n : ℕ}

section

variable {A B : X.Act} {k : ℤ} {e h : ℝ}

lemma OnTrack.iso (t : OnTrack G P n k e h A) (i : A ≅ B) :
    OnTrack G P n k e h B where
  e_nonneg := t.e_nonneg
  h_nonneg := t.h_nonneg
  covers := P.iso t.covers i
  mass_le := ((X.P I).mass_iso i.symm).le.trans t.mass_le
  tail := ((X.P _).mass_iso ((X.P _).lower_iso _ i.symm).some).le.trans t.tail
  gap_tail := ((X.P _).mass_iso ((X.P _).lower_iso _ i.symm).some).le.trans t.gap_tail

lemma OnTrack.map (t : OnTrack G P n k e h A) (d : ∀ z, (X.P z).Display (X'.P z) F)
    (p : P.covers n e h A → P'.covers n e h (F.obj A)) :
    OnTrack G P' n k e h (F.obj A) where
  e_nonneg := t.e_nonneg
  h_nonneg := t.h_nonneg
  covers := p t.covers
  mass_le := ((d _).mass _).le.trans t.mass_le
  tail := (display_tail (d _) ..).le.trans t.tail
  gap_tail := (display_tail (d _) ..).le.trans t.gap_tail

@[expose] def Port.pull (P' : Port X') (F : X.Act ⥤ X'.Act) : Port X where
  covers n e h A := P'.covers n e h (F.obj A)
  iso p i := P'.iso p (F.mapIso i)
  mono p := P'.mono p

lemma onTrack_pull (d : ∀ z, (X.P z).Display (X'.P z) F) :
    OnTrack G (P'.pull F) n k e h A ↔ OnTrack G P' n k e h (F.obj A) :=
  ⟨fun t => t.map d id, fun t =>
    ⟨t.e_nonneg, t.h_nonneg, t.covers, ((d _).mass _).ge.trans t.mass_le,
      (display_tail (d _) ..).ge.trans t.tail, (display_tail (d _) ..).ge.trans t.gap_tail⟩⟩

lemma Debit.map {q : Tests X} {q' : Tests X'} (p : Debit q n e h A)
    (d : (X.P I).Display (X'.P I) F)
    (ok : ∀ η g, 0 ≤ η → q' η g → ∃ f, q η f ∧ ∀ B, g (F.obj B) ≤ f B) :
    Debit q' n e h (F.obj A) := by
  induction p with
  | narrow sl m a =>
    refine .narrow ⟨d.ge_iff.mpr sl.1, d.low sl.2⟩ ((d.mass _).le.trans m) ?_
    intro η g hη hg
    obtain ⟨f, hf, le⟩ := ok η g hη hg
    exact (le _).trans (a η f hη hf)
  | cone t _ _ i j => exact .cone (t.map d.exact) i j
  | mono _ l r i => exact i.mono l r
  | iso _ u i => exact i.iso (F.mapIso u)

end

variable {C D η : ℝ}
  {S : X.Act ⥤ Y.Act} {S' : X'.Act ⥤ Y'.Act}
  {err : ℝ → X.Act → ℝ} {err' : ℝ → X'.Act → ℝ}

lemma Launch.pull (l : Launch G n R' C D S' err')
    (x : (X.P I).Display (X'.P I) F)
    (y : ∀ z, (Y.P z).Display (Y'.P z) J)
    (iso : ∀ A, Nonempty (J.obj (S.obj A) ≅ S'.obj (F.obj A)))
    (same : ∀ f A, err' f (F.obj A) = err f A) :
    Launch G n (R'.pull J) C D S err := by
  intro A p hp hx f lo hi
  have t := l (F.obj A) hp ⟨x.ge_iff.mpr hx.1, x.low hx.2⟩ lo hi
  rw [same, x.mass] at t
  exact (onTrack_pull y).mpr (t.iso (iso A).some.symm)

variable {L : X.Coef ⥤ Y.Act} {L' : X'.Coef ⥤ Y'.Act}
  {β : X.Γ (G.label n) ⋙ L ⟶ S} {β' : X'.Γ (G.label n) ⋙ L' ⟶ S'}

lemma Advance.pull (a : Advance G n P' R' C D η β')
    (x : ∀ z, (X.P z).Display (X'.P z) F)
    (y : ∀ z, (Y.P z).Display (Y'.P z) J)
    {H : X.Coef ⥤ X'.Coef} (xh : X.Q.Display X'.Q H)
    (ev : ∀ A, H.obj ((X.Γ (G.label n)).obj A) ≅ (X'.Γ (G.label n)).obj (F.obj A))
    (iso : ∀ A, J.obj (S.obj A) ≅ S'.obj (F.obj A))
    (seed : L ⋙ J ≅ H ⋙ L')
    (sq : ∀ A, J.map (β.app A) ≫ (iso A).hom =
      seed.hom.app _ ≫ L'.map (ev A).hom ≫ β'.app (F.obj A)) :
    Advance G n (P'.pull F) (R'.pull J) C D η β := by
  intro k e h A t M q hq B f tri
  rw [← xh.mass M, onTrack_pull y]
  refine a ((onTrack_pull x).mp t) _ (hq.display xh (ev A))
    (b := (iso A).inv ≫ J.map f) ?_
  refine ((y I).exact tri).of_iso (seed.app M) (iso A) (Iso.refl _) ?_ (by simp)
  have hn := seed.hom.naturality q
  -- composed functor object expressions
  erw [J.map_comp, Category.assoc, sq A, ← Category.assoc, hn, L'.map_comp,
    Category.assoc, Category.assoc]
  rfl

/-! ### Inflating costs -/

lemma Launch.inflate (l : Launch G n R C D S err) (hc : 0 < C)
    {C' D'} (c : C ≤ C') (d : D ≤ D') : Launch G n R C' D' S err := by
  intro A p hp slim f lo hi
  have t := l A hp slim lo hi
  exact t.mono
    (mul_le_mul_of_nonneg_right c (nonneg_of_mul_nonneg_right t.e_nonneg hc))
    (mul_le_mul_of_nonneg_right d ((X.P I).mass_nonneg A))

lemma Advance.inflate (a : Advance G n P R C D η β) (hc : 0 ≤ C) (hη : 0 ≤ η)
    {C' D' η'} (c : C ≤ C') (d : D ≤ D') (b : η ≤ η') : Advance G n P R C' D' η' β := by
  intro k e h A t M q hq B f tri
  have hh := t.h_nonneg
  refine (a t q hq tri).mono ?_ (mul_le_mul_of_nonneg_right d
    (add_nonneg hh (X.Q.mass_nonneg M)))
  exact mul_le_mul c (by gcongr) (add_nonneg t.e_nonneg (mul_nonneg hη hh)) (hc.trans c)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
