module

public import OAI.NumberTheory.Langlands.Digit.ShellAPI

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourLight
import OAI.NumberTheory.Langlands.Fr.RibbonBasic
import OAI.NumberTheory.Langlands.Fr.Span
import OAI.NumberTheory.Langlands.Digit.MovesGenerators
import OAI.NumberTheory.Langlands.Study.StudyWittModule
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower

/-!
# Analytic presentations

For a list of analytic columns warmed at weights depending on duration/depth
but not on the sheet point:
* Provided the module contains an analytic lattice, it is locally constant
  on classical points through any bounded depth.
* For such lists varying stepwise with slit coordinate, on every high enough
  grid and on every study pulled back from the sheet, the resulting shells
  are analytically presented.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Digit Period Filter Matrix _root_.Topology
open scoped AlgebraicGeometry.Langlands.Berk

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "V" => ι → FrameC p
local notation "Mod" => Submodule (AinfC p) (ι → FrameC p)

structure Bulb (X : Sheet p) (ι : Type) where
  v : X.Pt → ι → FrameC p
  weight : ℝ → ℝ

variable {X : Sheet p}

namespace Bulb

open AlgebraicGeometry.Langlands

structure Lit (b : Bulb X ι) (B : ℝ) : Prop where
  ray : X.Ray b.v
  cont : Continuous b.weight
  range {D} : B ≤ D → b.weight D ∈ Set.Icc 0 D

def paint (b : Bulb X ι) (D : ℝ) (z : X.Pt) :=
  lag (b.weight D) (A ∙ b.v z)

def image (s : List (Bulb X ι)) (D : ℝ) (z : X.Pt) :=
  (⨆ b ∈ s, b.paint D z) ⊔ deep p ι D

omit [Fintype ι] [DecidableEq ι] in
lemma image_le {s : List (Bulb X ι)} {D z} {M : Mod} :
    image s D z ≤ M ↔ (∀ b ∈ s, b.paint D z ≤ M) ∧ deep p ι D ≤ M := by
  simp [image]

variable {s : List (Bulb X ι)} {B : ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma image_le_of_diff {z z' : X.Pt} {D}
    (h : ∀ b ∈ s, b.v z - b.v z' ∈ image s D z') :
    image s D z ≤ image s D z' := by
  refine image_le.mpr ⟨fun b hb => ?_, le_sup_right⟩
  have hi : A ∙ b.v z ≤ A ∙ b.v z' ⊔ image s D z' := by
    rw [← span_move (h b hb)]
    exact le_sup_left
  rw [paint]
  apply (lag_mono hi).trans
  rw [lag_sup]
  exact sup_le ((image_le.mp le_rfl).1 b hb) lag_le_self

lemma stable {x : X.Pt → Fr p ι} (hx : X.Bright x) (hl : ∀ b ∈ s, b.Lit B)
    (hd : ∀ z, ∀ D ≥ B, span D (x z) ≤ image s D z)
    (z : X.Pt) (U : ℝ) :
    ∀ᶠ z' in 𝓝 z, ∀ D ∈ Set.Icc B U, image s D z' = image s D z := by
  have near {x : X.Pt → Fr p ι} (hx : X.Bright x) :
      ∀ᶠ z' in 𝓝 z, ∀ b ∈ s, b.v z' - b.v z ∈ span U (x z') := by
    refine (eventually_all_finite (I := {b | b ∈ s}) ?_).mpr fun b hb =>
      (hl b hb).ray.near hx z U

    exact List.finite_toSet s
  filter_upwards [near hx, near (X.bright_const (x z))] with z' h₁ h₂ D hD
  refine le_antisymm
    (image_le_of_diff fun b hb => hd _ _ hD.1 (span_anti hD.2 (h₂ b hb)))
    (image_le_of_diff fun b hb => hd _ _ hD.1 (span_anti hD.2 ?_))
  rw [← neg_sub]
  exact neg_mem (h₁ b hb)

open Classical in
private lemma shape_padded [ShapeAPI p.val]
    (g b : GL ι ℚ_[p.val]) (z : X.Pt) {D} (hd : 0 ≤ D)
    {I : Set (Bulb X ι)} [Fintype I] (hs : ∀ a ∈ s, a ∈ I)
    (w : I → ι → A)
    (hn : ∀ i : I, 0 ≤ i.val.weight D)
    (hw : ∀ i : I, i.val.v z - cols (rat g).val (w i) ∈ deep p ι D) :
    shape g b (image s D z) =
      shift D (Digit.std p _) ⊔ ⨆ i : I,
        shift (i.val.weight D) (A ∙ dp g b (if i.val ∈ s then w i else 0)) := by
  let v (i : I) := if i.val ∈ s then i.val.v z else 0
  have e : (⨆ a ∈ s, a.paint D z) = ⨆ i : I, lag (i.val.weight D) (A ∙ v i) := by
    apply le_antisymm
    · refine iSup₂_le fun a ha => le_iSup_of_le (⟨a, hs a ha⟩ : I) ?_
      simp [v, ha, paint]
    · refine iSup_le fun i => ?_
      by_cases h : i.val ∈ s
      · simpa [v, h, paint] using le_iSup₂ (f := fun a (_ : a ∈ s) => a.paint D z) i.val h
      · exact lag_le_self.trans (by simp [v, h])
  rw [image, e]
  apply shape_lags _ _ hd _ v _ hn
  intro i
  by_cases h : i.val ∈ s
  · simpa [v, h] using hw i
  · simp [v, h]

open Real

local notation "Digi" n:arg => Period.Rel (Grid.top p ι n) (Grid.bot p ι n)

lemma presents [ShapeAPI p.val] [ShellAPI]
    (r : ℝ → List (Bulb X ι)) (hr : StepOn r (slit p))
    (hl : ∀ u ∈ slit p, ∀ a ∈ r u, a.Lit B)
    {T} (ht : 0 ≤ T) (hb : B ≤ T)
    {S : Study (K p)} {O : Set (BLine (K p))} {f : K p → X.Pt}
    (reg : ∀ b : Ban (K p) X.A, S.RegOn O (fun t => Ban.eval (f t) b)) :
    ∀ᶠ n : ℕ in atTop, ∀ U : K p → DShell p (Digi n),
      (∀ z, ∀ u ∈ slit p, U z u =
        shape (Grid.top p ι n) (Grid.bot p ι n) (image (r u) (T * exp (-u)) (f z))) →
      PresentedOn S O U := by
  classical
  let I := ⋃ l ∈ r '' slit p, {a | a ∈ l}
  have fin : I.Finite := hr.finite_image.biUnion fun l _ => l.finite_toSet
  let := fin.fintype
  have sub u (hu : u ∈ slit p) : ∀ a ∈ r u, a ∈ I :=
    fun _ ha => Set.mem_iUnion₂.mpr ⟨_, ⟨u, hu, rfl⟩, ha⟩
  have hL (i : I) : i.val.Lit B := by
    obtain ⟨l, ⟨u, hu, rfl⟩, h⟩ := Set.mem_iUnion₂.mp i.prop
    exact hl u hu _ h
  filter_upwards [eventually_all.mpr fun i => (hL i).ray.clear (T * p.val)] with n hn
  choose w hw using hn

  let w' (z : K p) (i : I) : ι → A := fun j => Sheet.pen (f z) (w i j)
  let g := Grid.top p ι n
  let b := Grid.bot p ι n
  let a (l : List (Bulb X ι)) z (i : I) := present g b (if i.val ∈ l then w' z i else 0)
  have ar l i : S.MRegOn O (fun z => a l z i) := by
    by_cases h : i.val ∈ l
    · simp only [a, h, ↓reduceIte]
      apply Study.MRegOn.map _ (present g b)
      exact Study.mRegOn_pi fun j => (Sheet.study reg _).mRegOn
    · simp only [a, h, ↓reduceIte]
      exact Study.mRegOn_const _
  have db u (hu : u ∈ slit p) : B ≤ T * exp (-u) :=
    hb.trans (le_mul_of_one_le_right ht (exp_neg_bounds _ hu).1)
  intro U e
  refine ⟨0, T, .generators (fun u => a (r u)) (hr.map a) (fun _ _ i => ar _ i)
    (fun i u => i.val.weight (T * exp (-u))) _ (isShellOn_std.delta T) ?_ ?_ ?_ ?_⟩
  · exact betweenOn_zero.mpr fun u _ => ⟨le_rfl, shift_le (by positivity)⟩
  · exact fun i => ((hL i).cont.comp (by fun_prop)).aemeasurable
  · intro i u hu
    simpa using (hL i).range (db u hu)
  · intro z _ u hu
    rw [e z u hu]
    exact shape_padded g b (f z) (by positivity) (sub u hu) (w' z)
      (fun i => ((hL i).range (db _ hu)).1)
      (fun i => deep_anti (mul_le_mul_of_nonneg_left (exp_neg_bounds _ hu).2.le ht)
        (hw i (f z)))

end Bulb

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
