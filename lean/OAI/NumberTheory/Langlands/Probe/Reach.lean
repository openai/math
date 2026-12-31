module

public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
public import OAI.NumberTheory.Langlands.Probe.Tuned
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Using the comparison principle
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open DG CategoryTheory

variable {ι : Type}

section

variable {C D A B : TriCat.{0}}
  {Γ : (ι → ℚ) → C ⥤ A} {Δ : (ι → ℚ) → D ⥤ B} {F : C ⥤ D} {G : A ⥤ B}
  {P : Price A} {Q : Price B} {V : Price C} {W : Price D} {a b : ℝ}

/-- Square up to object isomorphisms. -/
def Square (Γ : (ι → ℚ) → C ⥤ A) (Δ : (ι → ℚ) → D ⥤ B) (F : C ⥤ D) (G : A ⥤ B) : Prop :=
  ∀ x X, Nonempty ((Δ x).obj (F.obj X) ≅ G.obj ((Γ x).obj X))

lemma Square.refl (Γ : (ι → ℚ) → C ⥤ A) : Square Γ Γ (𝟭 C) (𝟭 A) :=
  fun _ _ => ⟨Iso.refl _⟩

lemma Square.relay (s : Square Γ Δ F G)
    (ge : ∀ ⦃p X⦄, P.Ge p X → Q.Ge (p-a) (G.obj X))
    (low : ∀ ⦃p X⦄, P.Low p X → Q.Low (p+b) (G.obj X))
    (mass : ∃ K : ℝ, ∀ X, Q.mass (G.obj X) ≤ K * P.mass X) :
    Relay Γ Δ P Q F a b where
  ge h := (Tuned.of_iso (s _ _)).ge.mpr (ge h)
  low h := (Tuned.of_iso (s _ _)).low.mpr (low h)
  mass x := by
    obtain ⟨K,k⟩ := mass
    refine ⟨max 1 K, by positivity, fun X => ?_⟩
    rw [Q.mass_iso (s x X).some]
    exact (k _).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (P.mass_nonneg _))

lemma Relay.of_tuned
    (h : ∀ x X, Tuned P ((Γ x).obj X) Q ((Δ x).obj (F.obj X))) :
    Relay Γ Δ P Q F 0 0 where
  ge u := by rw [sub_zero]; exact (h _ _).ge.mp u
  low u := by rw [add_zero]; exact (h _ _).low.mp u
  mass x := ⟨1, one_pos, fun X => by rw [one_mul, (h x X).mass]⟩

lemma Square.tuned (s : Square Γ Δ F G) (h : P.Display Q G) (x X) :
    Tuned P ((Γ x).obj X) Q ((Δ x).obj (F.obj X)) :=
  (Tuned.display h _).trans (Tuned.of_iso (s x X)).symm

lemma Reached.ge (r : Reached V W F a b) {p X} (h : V.Ge p X) :
    W.Ge (p-a) (F.obj X) := by
  intro q l
  have l' : q + a < p := by linarith
  simpa using r.high (h l')

lemma Reached.strict (r : Reached V W F a a) : V.Strict W F a :=
  ⟨fun _ _ => r.high, fun _ _ => r.low⟩

lemma Reached.mapBounded (r : Reached V W F a b) : V.MapBounded W F := by
  refine ⟨⟨max a b, ⟨?_, ?_⟩⟩, r.mass⟩
  · intro _ _ h _ l
    exact r.ge h (l.trans_le (by gcongr; exact le_max_left ..))
  · intro _ _ h
    exact W.low_mono (r.low h) (by gcongr; exact le_max_right ..)

lemma Relay.close {Q : Price A} (h : P.Close Q a) (Γ : (ι → ℚ) → C ⥤ A) :
    Relay Γ Γ P Q (𝟭 C) a a :=
  (Square.refl Γ).relay (fun _ _ => h.disp.ge) h.disp.low ⟨_,h.mass⟩

end

variable [ComparisonAPI] [Fintype ι] {d : ι → ℕ}
  {C D : DGCat.{0}} [Stable C] [Stable D] {A B : TriCat.{0}}
  {Γ : (ι → ℚ) → C.triCat ⥤ A} {Δ : (ι → ℚ) → D.triCat ⥤ B}
  {P : Price A} {Q : Price B} {V : (ι → ℂ) → Price C.triCat}
  {W : (ι → ℂ) → Price D.triCat} {z : ι → ℂ} {a b : ℝ}

lemma Relay.reach_of_enh {F : C.triCat ⥤ D.triCat}
    (r : Relay Γ Δ P Q F a b) (G : Enh C D) (eq : G.h = F)
    (v : View d Γ P V) (m : Model d Δ Q W) (hz : z ∈ upper) :
    Reached (V z) (W z) F a b := by
  subst F
  exact ComparisonAPI.reach G v m r hz

lemma Relay.reach_strict {F : Strict C D}
    (r : Relay Γ Δ P Q F.h a b)
    (v : View d Γ P V) (m : Model d Δ Q W) (hz : z ∈ upper) :
    Reached (V z) (W z) F.h a b :=
  r.reach_of_enh F.enh F.enh_h v m hz

lemma Relay.reach_id {Δ : (ι → ℚ) → C.triCat ⥤ B} {W}
    (r : Relay Γ Δ P Q (𝟭 _) a b)
    (v : View d Γ P V) (m : Model d Δ Q W) (hz : z ∈ upper) :
    Reached (V z) (W z) (𝟭 _) a b :=
  r.reach_of_enh C.eta C.eta_h v m hz

lemma View.disp {Q : Price A} {W}
    (v : View d Γ P V) (m : Model d Γ Q W)
    (h : P.Close Q a) (hz : z ∈ upper) :
    (V z).Disp (W z) a :=
  ((Relay.close h Γ).reach_id v m hz).strict.disp

end OAI.NumberTheory.Langlands.Probe
