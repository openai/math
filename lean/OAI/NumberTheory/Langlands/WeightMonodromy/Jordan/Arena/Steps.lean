module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena.Offset
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.Grading.Copies

/-!
# Assembly steps of the Jordan vertical grading

* High layouts extend through a grading not depending on the copy coordinate.
* High layouts extend to their offset grade, with required critical matching there.
* From here late layouts continue using exact orbit arrays.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena

open scoped Ac
open BiproData

variable {C : Ac} [Abel C]

variable [Measured C] {b : Board} {p : Pace} {full : Zone} {tiny : ℝ}
variable {A B : C} {α : Type} [Fintype α] {X : α → Win C}
variable (s : ∀ a, Sail b p full tiny (X a)) (K : α → Zone)
variable {ε : ℝ} {n : ℕ}

/-- Vertical arena move. -/
def move (G : Grading A B (Fin (n + 1))) : Move A B where
  ι := _
  gr := G

omit [Measured C] in
theorem Lane.transfer {G : Grading A B (Fin (n + 1))} {i} {Z : Win C} {I J : Zone}
    {f : Mor (I.atW Z) A} {g : Mor (J.atW Z) B} (lane : Lane G i Z I J f g)
    {U : Sb A} {V : Sb (I.atW Z)} {T : Sb (J.atW Z)}
    (hV : f.push V ≤ U) (hT : T ≤ (I.cut J Z).push V) :
    g.push T ≤ G.grSub U := by
  refine le_trans ?_ (G.le_grSub U i)
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hxy⟩ := hT hy
  exact ⟨_, hV ⟨_, hx, rfl⟩, lane hxy⟩

section

variable (P : On (fun c => (K c).atW (X c)) A)

def atlas (h) (l : b.Late h) : Layout A (b.O h) :=
  P.assemble (fun a => ((s a).orbit (K a) h l).layout)

theorem atlas_zero (h) (l : b.Late h) :
    (atlas s K P h l).defect (len C) = 0 := by
  simp [atlas, P.defect_assemble]

theorem incl_atlas (h) (l : b.Late h) (a o) :
    (P.incl a).push (((s a).orbit (K a) h l).block o) ≤ (atlas s K P h l).image o := by
  rw [atlas, P.image_assemble, Mor.push_le_iff, P.pull_collect, Layout.image_layout]

def finalBook (e : 0 ≤ ε) : Lates (len C) A b ε where
  orbit := atlas s K P
  defect h hh := (atlas_zero s K P h hh).le.trans e

def Landed (D : Lates (len C) A b ε) : Prop :=
  ∀ h l, (D.orbit h l).Aligns (len C) (atlas s K P h l) ε

theorem final_landed (e : 0 ≤ ε) :
    Landed s K P (finalBook s K P e) :=
  fun _ _ => Layout.Aligns.refl e

theorem final_match (e : 0 ≤ ε) (budget : 1000 * p.γ * len C A ≤ ε)
    (fine : ∀ a, (K a).size ≤ tiny) :
    (finalBook s K P e).Matched := by
  intro h h' l l' g m
  change (atlas s K P h l).Refines _ (atlas s K P h' l') _ _
  refine Layout.Aligns.of_image (δ := p.γ * len C A) ?_ ?_
  · intro T ht
    apply P.codim_le_mul
    intro a
    apply (s a).orbit_match _ h h' l l' g m (fine a)
    intro o
    rw [← Mor.push_le_iff]
    refine le_trans (le_inf ?_ ?_) (ht (g o))
    · exact (Mor.push_mono _ inf_le_left).trans ((incl_atlas s K P h l a o).trans
        (Layout.image_le_map _ g o))
    · exact (Mor.push_mono _ inf_le_right).trans (incl_atlas s K P h' l' a (g o))
  · rw [Layout.defect_map, atlas_zero, atlas_zero]
    linarith

theorem continue_down (D : Lates (len C) A b ε) (land : Landed s K P D) (e : 0 ≤ ε)
    (G : Grading A B (Fin (n + 1)))
    (J : Fin (n + 1) × α → Zone) (sub : ∀ i a, (J (i, a)).Sub (K a))
    (Q : On (fun c => (J c).atW (X c.2)) B)
    (lane : ∀ i a, Lane G i (X a) (K a) (J (i, a)) (P.incl a) (Q.incl (i, a))) :
    (move G).OnLates D (finalBook (fun c => s c.2) J Q e) := by
  intro h l
  have ha := land h l
  suffices copy : G.Copies (len C) (atlas s K P h l)
      (atlas (fun c => s c.2) J Q h l) 0 from
    (copy.aligns_left ha.symm).mono (zero_add _).le
  refine Grading.Copies.of_image (δ := 0) ?_ (by rw [atlas_zero, atlas_zero]; simp)
  intro T ht
  rw [← zero_mul (len C B)]
  refine Q.codim_le_mul T ?_
  rintro ⟨i, a⟩
  have cover (o) : ((s a).orbit (J (i, a)) h l).block o ≤ (Q.incl (i, a)).pull T := by
    rw [← Mor.push_le_iff]
    refine le_trans (le_inf ((lane i a).transfer (incl_atlas s K P h l a o)
      ((s a).orbit_cut (sub i a) h l o)) ?_) (ht o)
    exact incl_atlas (fun c => s c.2) J Q h l (i, a) o
  have ht' : ⊤ ≤ (Q.incl (i, a)).pull T := by
    simpa using ((s a).orbit (J (i, a)) h l).part_le Set.univ (fun o _ => cover o)
  rw [top_le_iff.mp ht', Length.sb_top, sub_self, zero_mul]
end

variable (P : On (fun c : α × Fin p.N => (K c.1).atW (X c.1)) A)

/-- Extension independent of our offset column; preserves display convention. -/
theorem through (D : Highs (len C) A b ε) (fly : Flying s K P D 5)
    (G : Grading A B (Fin (n + 1))) (budget : 1000 * p.γ * len C A ≤ ε)
    (J : Fin (n + 1) × α → Zone) (sub : ∀ i a, (J (i, a)).Sub (K a))
    (thick : ∀ z, (J z).size ∈ p.thick)
    (Q : On (fun c : (Fin (n + 1) × α) × Fin p.N => (J c.1).atW (X c.1.2)) B)
    (lane : ∀ i a j, Lane G i (X a) (K a) (J (i, a)) (P.incl (a, j)) (Q.incl ((i, a), j))) :
    ∃ D', (move G).OnHighs D D' ∧ Flying (fun z => s z.2) J Q D' 11 := by
  have part (h i a j v) :
      (((s a).wind h).leg (J (i, a)) (fun k => Q.incl ((i, a), k)) j).push
        ((s a).slot (J (i, a)) h v) ≤ G.grSub ((D.high h).image v) :=
    (((s a).wind h).lane_leg G i (sub i a) _ _ (lane i a) j).transfer
      (fly.showSlot h a j v) ((s a).slot_cut (sub i a) h v)
  have span (h) := slots_span (fun z => s z.2) J Q h (fun z => .inl (thick z))
    (fun v => G.grSub ((D.high h).image v)) (fun z j v => part h z.1 z.2 j v)
  choose M copy defect contains using fun h =>
    G.exists_copies (span h) (ε := 11 * p.γ * len C B) (by
      rw [G.len_eq]
      linarith [fly.defect h])
  have small : 11 * p.γ * len C B ≤ ε := by
    rw [G.len_eq]
    linarith [mul_nonneg p.nonneg ((len C).nonneg A)]
  exact ⟨⟨M, fun h => (defect h).trans small⟩, fun h => (copy h).mono small, defect,
    fun h z j v => (part h z.1 z.2 j v).trans (contains h v)⟩

variable {s K P} in
omit [Fintype α] in
theorem Flying.mono {D : Highs (len C) A b ε} {c d : ℝ}
    (h : Flying s K P D c) (hle : c ≤ d) : Flying s K P D d where
  defect k := (h.defect k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle p.nonneg) (Length.nonneg ..))
  showSlot := h.showSlot

def lower (t : ∀ a, Tide p (K a) n) (c : Fin (n + 1) × α × Fin p.N) : Zone :=
  ((t c.2.1).grid c.2.2).layer c.1

/-- The offset grading proper, including critical matching. -/
theorem descend (D : Highs (len C) A b ε) (fly : Flying s K P D 11)
    (G : Grading A B (Fin (n + 1))) (budget : 1000 * p.γ * len C A ≤ ε)
    (t : ∀ a, Tide p (K a) n)
    (Q : On (fun c => (lower K t c).atW (X c.2.1)) B)
    (lane : ∀ i a j, Lane G i (X a) (K a) (lower K t (i, a, j))
      (P.incl (a, j)) (Q.incl (i, a, j))) :
    ∃ D', (move G).OnHighs D D' ∧ D'.Matched ∧
      Landed (fun z => s z.2.1) (lower K t) Q D'.lates := by
  rw [← G.len_eq] at budget
  have hnn := mul_nonneg p.nonneg ((len C).nonneg B)
  let r a i (hi : i ∉ (t a).rim) :
      Sail.Row (X := X a) G i (t a) (fun j => P.incl (a, j)) :=
    ⟨hi, fun j => Q.incl (i, a, j), fun j => lane i a j⟩
  have crit (h) (c : ¬ b.Late h) (a i hi j v) :
      (s a).seed (r a i hi) h j v ≤ G.grSub ((D.high h).image v) :=
    ((s a).seed_le (r a i hi) h c j v).trans (G.grSub_mono (fly.showSlot h a j v))
  have reach (h) (c : ¬ b.Late h) (T : Sb B)
      (ht : ∀ a i hi j v, (s a).seed (r a i hi) h j v ≤ T) :
      len C B - (len C).sb T ≤ 4 * p.γ * len C B :=
    codim_down s K t Q T (fun i a k core hi =>
      (s a).seed_codim (r a i hi) h c T (ht a i hi) k core)
  have late (h) (l : b.Late h) (i a j v) :
      (Q.incl (i, a, j)).push ((s a).slot (lower K t (i, a, j)) h v) ≤
        G.grSub ((D.high h).image v) := by
    have show0 := fly.showSlot h a j v
    rw [Wind.leg_eq _ ((s a).calm h l)] at show0
    exact (lane i a j).transfer show0 ((s a).slot_cut (((t a).grid j).sub i) h v)
  have reach_late (h) (l : b.Late h) (T : Sb B)
      (ht : ∀ i a j v, (Q.incl (i, a, j)).push ((s a).slot (lower K t (i, a, j)) h v) ≤ T) :
      len C B - (len C).sb T ≤ p.γ * len C B := by
    refine Q.codim_le_mul T ?_
    rintro ⟨i, a, j⟩
    exact (s a).slot_spans _ h (.inr ⟨l, (t a).thin j i⟩) _ (fun v =>
      Mor.push_le_iff.mp (ht i a j v))
  have span h : (len C).Spans (fun v => G.grSub ((D.high h).image v))
      (4 * p.γ * len C B) := by
    intro T ht
    by_cases l : b.Late h
    · exact (reach_late h l T (fun _ _ _ v => (late h l ..).trans (ht v))).trans (by linarith)
    · exact reach h l T (fun _ _ _ _ v => (crit h l ..).trans (ht v))
  choose M copy defect contains using fun h =>
    G.exists_copies (span h) (ε := 19 * p.γ * len C B) (by
      rw [G.len_eq]
      linarith [fly.defect h])
  have small : 19 * p.γ * len C B ≤ ε := by linarith
  refine ⟨⟨M, fun h => (defect h).trans small⟩, fun h => (copy h).mono small, ?_, ?_⟩
  · intro h h' c c' g m
    change ((M h).map _).Refines (len C) ((M h').map _) g ε
    refine Layout.Aligns.of_image (δ := 4 * p.γ * len C B) ?_ ?_
    · intro T ht
      apply reach h c T
      intro a i hi j v
      refine le_trans (le_inf ?_ ?_) (ht (g (b.orb h v)))
      · exact le_trans (le_trans (le_trans (crit h c ..) (contains h v))
          ((M h).image_le_map _ _)) (Layout.image_le_map _ g _)
      · apply (s a).seed_match (r a i hi) h h' c c' g m
        intro v' e
        rw [← e]
        exact ((crit h' c' ..).trans (contains h' v')).trans ((M h').image_le_map _ _)
    · simp only [Layout.defect_map]
      linarith [defect h, defect h']
  · intro h l
    change ((M h).map _).Aligns _ _ _
    refine Layout.Aligns.of_image (δ := p.γ * len C B) ?_ ?_
    · intro T ht
      apply reach_late h l T
      intro i a j v
      refine le_trans (le_inf ?_ ?_) (ht (b.orb h v))
      · exact ((late h l ..).trans (contains h v)).trans ((M h).image_le_map _ _)
      · refine le_trans (Mor.push_mono _ ((s a).orbit_slot _ h l v)) ?_
        exact incl_atlas (fun z => s z.2.1) _ Q h l (i, a, j) _
    · rw [Layout.defect_map, atlas_zero]
      linarith [defect h]

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena
