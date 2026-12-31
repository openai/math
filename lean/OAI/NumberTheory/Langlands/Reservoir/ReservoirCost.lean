module
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirTip
public import OAI.NumberTheory.Langlands.PriceTariff
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Wires.WindowTorque
import OAI.NumberTheory.Langlands.Wires.WindowLength

/-! Cost and phase bounds in effective coefficients, from the tips. -/

public section
namespace OAI.NumberTheory.Langlands.Reservoir
open _root_.CategoryTheory DG Depths
open scoped Ac

variable {I : Type} {U : UFrame I} {P : I → Cloud} {w : Width}
  [Serre.Available.{0}] [Brew] [∀ i, QLinear (P i).C] [Db.Law]

local notation "j" => Db.up (basin U P w)

private theorem up_ext {X Y Z : basin U P w} {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) :
    (Eff U P w).triCat.ext ((j).obj X) ((j).obj Y) ((j).obj Z) :=
  ((Db.Law.seed _).short h).ext

section
variable {E : TriCat.{0}} {F : (Eff U P w).triCat ⥤ E} (h : TriCat.Exact F)
  {Q : Cuts E} {p : ℝ}
include h

theorem up_high (a : ∃ q, ∀ M, Q.High q (F.obj ((j).obj M)))
    (b : ∀ X, Q.High p (F.obj (full U P w X))) (M) :
    Q.High p (F.obj ((j).obj M)) :=
  (U.brew P).W.window_high (w := w) Q _ (fun _ _ _ _ _ u ↦ (up_ext u).map h) a b M


theorem up_low (a : ∃ q, ∀ M, Q.Low q (F.obj ((j).obj M)))
    (b : ∀ X, Q.Low p (F.obj (full U P w X))) (M) :
    Q.Low p (F.obj ((j).obj M)) :=
  (U.brew P).W.window_low (w := w) Q _ (fun _ _ _ _ _ u ↦ (up_ext u).map h) a b M

theorem up_ge (a : ∃ q, ∀ M, Q.Ge q (F.obj ((j).obj M)))
    (b : ∀ X, Q.Ge p (F.obj (full U P w X))) (M) :
    Q.Ge p (F.obj ((j).obj M)) :=
  (U.brew P).W.window_ge (w := w) Q _ (fun _ _ _ _ _ u ↦ (up_ext u).map h) a b M
end

local notation "R" => effPrice U P w

theorem tip_mass {d : ℝ} (hd : 0 ≤ d) (k : d ≤ w) (X) :
    (R).mass (tip U P w k X) = d / w * (U.brew P).W.rank X := by
  refine (Db.up_mass _ _).trans ?_
  refine (Aperture.normalize_len _ w ((U.brew P).W.pane k X)).trans ?_
  rw [Wires.len_pane, max_eq_left hd, div_mul_eq_mul_div]

theorem full_mass (X) : (R).mass (full U P w X) = (U.brew P).W.rank X := by
  simpa only [div_self w.2.ne', one_mul] using tip_mass w.2.le le_rfl X


variable {φ : (Eff U P w).Obj → ℝ} (t : (Eff U P w).triCat.Tariff φ) {c : ℝ}
include t

theorem cost_up (b : ∀ M, φ ((j).obj M) ≤ c * len _ M) :
    ∀ X, φ X ≤ c * (R).mass X := by
  refine t.bound (-1/2) (fun X ↦ ?_)
  obtain ⟨M, ⟨i⟩⟩ := Db.lifts_unit X
  rw [← t.iso i, ← Price.mass_iso _ i, Db.up_mass]
  exact b M

theorem cost_tip (hc : 0 ≤ c)
    (b : ∃ r, 0 ≤ r ∧ ∀ M, φ ((j).obj M) ≤ r * len _ M)
    (test : ∀ d : Width, ∀ k : d ≤ w, ∀ X,
      φ (tip U P w k X) ≤ c * (R).mass (tip U P w k X)) :
    ∀ X, φ X ≤ c * (R).mass X := by
  obtain ⟨r, hr, u⟩ := b
  have e (x : ℝ) (M : Win (U.brew P).C w) :
      x / w * len _ M = x * len _ (Aperture.normalize _ w M) := by
    rw [Aperture.normalize_len, div_mul_eq_mul_div, mul_div_assoc]
  refine cost_up t (fun M ↦ ?_)
  rw [← show _ = c * len _ M from e c M]
  refine (U.brew P).W.slice_bound
    (p := fun X ↦ φ ((j).obj X)) (div_nonneg hc w.2.le) (div_nonneg hr w.2.le)
    (fun _ _ _ _ _ h ↦ t.ext (up_ext h)) ?_ ?_ M
  · intro X Y Z f g h
    rw [e]
    exact (t.right (up_ext h)).trans (by gcongr; exact u X)
  · intro δ hδ
    let d : Width := ⟨min δ w, lt_min hδ w.2⟩
    have k : d ≤ w := min_le_right δ (w : ℝ)
    refine ⟨d, k, d.2, min_le_left .., fun X ↦ ?_⟩
    rw [e, ← Db.up_mass (basin U P w)]
    exact test d k X

end OAI.NumberTheory.Langlands.Reservoir
