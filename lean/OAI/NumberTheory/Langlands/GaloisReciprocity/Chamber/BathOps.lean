module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Thermal.Lag

/-!
# Marker bath API

Literal multi-axis digits. The bath factors and obeys the invariances
of lag, in particular GL and hitting.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {R : Type} [CommRing R] [Finite R] (g : DigitPack R)
  {ι κ : Type}

namespace DigitPack

lemma agree_strips [Finite ι] (j) (x y : ι → g.S) :
    (g.strips ι).Agree j x y ↔ ∀ i, g.strip.Agree j (x i) (y i) :=
  ⟨fun h i l hl => congrFun (h l hl) i, fun h l hl => funext fun i => h i l hl⟩

lemma agree_dot [Fintype ι] (x y v : ι → g.S) {j}
    (h : ∀ i, g.strip.Agree j (x i) (y i)) :
    g.strip.Agree j (v ⬝ᵥ x) (v ⬝ᵥ y) := by
  intro l hl
  change g.enc _ _ = g.enc _ _
  rw [← sub_eq_zero, g.linear _ _ _ _ (fun i k hk => h i k (hk.trans hl))]
  rw [show (fun i => g.enc (x i) l - g.enc (y i) l) = 0 from funext fun i =>
    sub_eq_zero.mpr (h i l hl), dotProduct_zero]

lemma agree_translate (x y z : g.S) (j) :
    g.strip.Agree j (x+z) (y+z) ↔ g.strip.Agree j x y := by
  have go (x y z : g.S) (h : g.strip.Agree j x y) : g.strip.Agree j (x+z) (y+z) := by
    simpa [dotProduct, Fin.sum_univ_two] using
      g.agree_dot ![x,z] ![y,z] (fun _ => 1) (j:=j) (fun i => by
        fin_cases i
        · exact h
        · intro k _; rfl)
  exact ⟨fun h => by simpa using go _ _ (-z) h, go _ _ _⟩

lemma agree_translate_many [Finite ι] (x y z : ι → g.S) (j) :
    (g.strips ι).Agree j (x+z) (y+z) ↔ (g.strips ι).Agree j x y := by
  simp only [agree_strips, Pi.add_apply, agree_translate]

lemma agree_linear [Finite ι] [Finite κ] (f : (ι → g.S) →ₗ[g.S] (κ → g.S))
    (x y : ι → g.S) (j) (h : (g.strips ι).Agree j x y) :
    (g.strips κ).Agree j (f x) (f y) := by
  classical
  let := Fintype.ofFinite ι
  rw [← f.toMatrix'_mulVec, ← f.toMatrix'_mulVec, agree_strips]
  intro i
  exact g.agree_dot x y (LinearMap.toMatrix' f i) ((g.agree_strips ..).mp h)

lemma agree_auto [Finite ι] [Finite κ] (f : (ι → g.S) ≃ₗ[g.S] (κ → g.S))
    (x y : ι → g.S) (j) :
    (g.strips κ).Agree j (f x) (f y) ↔ (g.strips ι).Agree j x y :=
  ⟨fun h => by simpa using g.agree_linear f.symm.toLinearMap _ _ _ h,
    g.agree_linear f.toLinearMap x y j⟩

/-- Axis sum merge. -/
def sumAxes (ι κ : Type) [Finite ι] [Finite κ] :
    ((g.Mark ι).prod (g.Mark κ)).Gate (g.Mark (ι ⊕ κ)) :=
  ⟨(Equiv.sumArrowEquivProdArrow ι κ g.S).symm, trivial⟩

/-- Put one marker on singleton axis set. -/
def singleAxis (ι : Type) [Unique ι] : g.Solo.Gate (g.Mark ι) :=
  ⟨(Equiv.funUnique _ _).symm, trivial⟩

end DigitPack

namespace Thermal
variable {S : Static} (T : Thermal S) {A : Alphabet}

lemma bath_ctrl [Finite ι] (p q : Port (g.Mark ι) A) (h : p.get = q.get) :
    S.run p (T.bath g ι) = S.run q (T.bath g ι) :=
  T.ctrl_lag _ p q h

lemma bathSolo_ctrl (p q : Port g.Solo A) (h : p.get = q.get) :
    S.run p (T.bathSolo g) = S.run q (T.bathSolo g) :=
  T.ctrl_lag _ p q h

lemma linear_bath [Finite ι] [Finite κ] (e : (g.Mark ι).Gate (g.Mark κ))
    (f : (κ → g.S) ≃ₗ[g.S] (ι → g.S)) (h : ∀ x, e.symm x = f x) :
    S.run e.port (T.bath g ι) = T.bath g κ :=
  T.gate_lag _ _ e (fun _ _ _ => by rw [h, h, g.agree_auto])

lemma substitution_bath [Finite ι] (e : g.Auto ι) :
    S.run (g.substitution e).port (T.bath g ι) = T.bath g ι :=
  T.linear_bath g _ e (fun _ => rfl)

lemma sumAxes_bath (ι κ : Type) [Finite ι] [Finite κ] :
    S.run (g.sumAxes ι κ).port
      (S.screen.adjoin (T.bath g ι) (T.bath g κ)) =
        T.bath g (ι ⊕ κ) :=
  T.prod_lag _ _ _ _ (fun j x y => by
    rw [g.agree_strips, g.agree_strips, g.agree_strips]
    exact Sum.forall)

lemma singleAxis_bath (ι : Type) [Unique ι] :
    S.run (g.singleAxis ι).port (T.bathSolo g) = T.bath g ι :=
  T.gate_lag _ _ _ (fun j x y => by
    rw [g.agree_strips, Unique.forall_iff]
    rfl)

lemma hit_bath [Finite ι] (f : A → ι → g.S)
    (e : (A.prod (g.Mark ι)).Gate (A.prod (g.Mark ι)))
    (h : ∀ (x : A) (y : ι → g.S), e.symm (x,y) = (x, y + f x)) :
    S.run e.port (S.screen.adjoin (T.heat A g.D) (T.bath g ι)) =
      S.screen.adjoin (T.heat A g.D) (T.bath g ι) :=
  T.hit_lag _ e (by
    rintro j ⟨x,y⟩ ⟨x',y'⟩
    rw [h,h]
    exact and_congr_right (fun he : x=x' => by subst x'; exact g.agree_translate_many ..))

lemma hit_bathSolo (f : A → g.S)
    (e : (A.prod g.Solo).Gate (A.prod g.Solo))
    (h : ∀ (x : A) (y : g.S), e.symm (x,y) = (x, y + f x)) :
    S.run e.port (S.screen.adjoin (T.heat A g.D) (T.bathSolo g)) =
      S.screen.adjoin (T.heat A g.D) (T.bathSolo g) :=
  T.hit_lag _ e (by
    rintro j ⟨x,y⟩ ⟨x',y'⟩
    rw [h,h]
    exact and_congr_right (fun he : x=x' => by subst x'; exact g.agree_translate ..))

end Thermal

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
