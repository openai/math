module

public import OAI.NumberTheory.Langlands.Brew
public import OAI.NumberTheory.Langlands.Wires.Running.RunPP
public import OAI.NumberTheory.Langlands.Wires.Up
public import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.Wires.Lattice

/-!
# Pointwise calculations on brew windows

`U.bsub P d X p`: raw sequence of cuts, pushed to brew.
`U.bedge P d c X Y f`: raw sequence of window arrows (possibly mixed widths).
Reducible aliases for `(U.jar P).sub` and `.map`.
Lemmas: whiskering, moves on cuts, graphs; rest mostly more specialized
typing of `ULPlan` lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac

open Filter Wires
open scoped Topology

variable [Serre.Available.{0}] [Brew]
variable {I : Type} (U : UFrame I) (P : I → Cloud) (d c : ℝ)
variable (X Y : (U.brew P).N)

local notation "A" => U.brew P
local notation "peek" => U.pass P

abbrev RawCut := ∀ i, Sb ((P i).W.eval d (peek i X))

abbrev RawEdge := ∀ i, Mor ((P i).W.eval d (peek i X)) ((P i).W.eval c (peek i Y))

abbrev bsub (p : U.RawCut P d X) : Sb ((A).W.eval d X) :=
  (U.jar P).sub ((A).W.eval d X) p

abbrev bedge (f : U.RawEdge P d c X Y) : Mor ((A).W.eval d X) ((A).W.eval c Y) :=
  (U.jar P).map ((A).W.eval d X) ((A).W.eval c Y) f

lemma bsub_surjective : Function.Surjective (U.bsub P d X) :=
  (U.jar P).sub_surjective _

lemma bsub_bot : U.bsub P d X (fun _ => ⊥) = ⊥ := (U.jar P).sub_bot _
lemma bsub_top : U.bsub P d X (fun _ => ⊤) = ⊤ := (U.jar P).sub_top _

lemma bsub_inf (p q : U.RawCut P d X) :
    U.bsub P d X (fun i => p i ⊓ q i) = U.bsub P d X p ⊓ U.bsub P d X q :=
  (U.jar P).sub_inf ((A).W.eval d X) p q

lemma bsub_sup (p q : U.RawCut P d X) :
    U.bsub P d X (fun i => p i ⊔ q i) = U.bsub P d X p ⊔ U.bsub P d X q :=
  (U.jar P).sub_sup ((A).W.eval d X) p q

lemma bsub_len (p : U.RawCut P d X) :
    Tendsto (fun i => (len (P i).C).sb (p i)) U.f (𝓝 ((len (A).C).sb (U.bsub P d X p))) :=
  (U.brew_transfers P).sb ((A).W.eval d X) p

lemma bedge_coeff (a : ∀ i, (P i).W.Mat (peek i X) (peek i Y)) :
    U.bedge P d d X Y (fun i => (P i).W.coeff (a i) d) =
      (A).W.coeff (U.bmat P X Y a) d :=
  rfl

lemma bedge_map (u : Mor X Y) :
    U.bedge P d d X Y (fun i => ((P i).W.eval d).map ((peek i).map u)) =
      ((A).W.eval d).map u :=
  rfl

lemma bedge_down (h : c ≤ d) :
    U.bedge P d c X X (fun i => (P i).W.down h (peek i X)) = (A).W.down h X := rfl

lemma bedge_tau [∀ i, (P i).Central] (t : ℝ) :
    U.bedge P d d X X (fun _ => tau t _) = tau t _ := rfl

section
variable (f g : U.RawEdge P d c X Y)

lemma bedge_add :
    U.bedge P d c X Y (fun i => f i + g i) = U.bedge P d c X Y f + U.bedge P d c X Y g :=
  (U.jar P).map_add ((A).W.eval d X) ((A).W.eval c Y) f g

lemma bedge_sub :
    U.bedge P d c X Y (fun i => f i - g i) = U.bedge P d c X Y f - U.bedge P d c X Y g :=
  (U.jar P).map_sub ((A).W.eval d X) ((A).W.eval c Y) f g

lemma bedge_seq {b Z} (u : U.RawEdge P c b Y Z) :
    U.bedge P d b X Z (fun i => f i ≫ₐ u i) =
      U.bedge P d c X Y f ≫ₐ U.bedge P c b Y Z u :=
  (U.jar P).map_seq ((A).W.eval d X) ((A).W.eval c Y) ((A).W.eval b Z) f u

lemma bedge_rk :
    Tendsto (fun i => (len (P i).C).rk (f i)) U.f
      (𝓝 ((len (A).C).rk (U.bedge P d c X Y f))) :=
  (U.brew_transfers P).rk ((A).W.eval d X) ((A).W.eval c Y) f

lemma bsub_range :
    U.bsub P c Y (fun i => (f i).range) = (U.bedge P d c X Y f).range :=
  (U.jar P).sub_range ((A).W.eval d X) ((A).W.eval c Y) f

lemma bsub_ker :
    U.bsub P d X (fun i => (f i).ker) = (U.bedge P d c X Y f).ker :=
  (U.jar P).sub_ker ((A).W.eval d X) ((A).W.eval c Y) f

lemma bsub_push (p : U.RawCut P d X) :
    U.bsub P c Y (fun i => (f i).push (p i)) =
      (U.bedge P d c X Y f).push (U.bsub P d X p) :=
  (U.jar P).sub_push ((A).W.eval d X) ((A).W.eval c Y) f p

lemma bsub_pull (q : U.RawCut P c Y) :
    U.bsub P d X (fun i => (f i).pull (q i)) =
      (U.bedge P d c X Y f).pull (U.bsub P c Y q) :=
  (U.jar P).sub_pull ((A).W.eval d X) ((A).W.eval c Y) f q

end

lemma bedge_up [∀ i, (P i).Central] (h : c ≤ d) :
    U.bedge P c d X X (fun i => (P i).W.up h (peek i X)) = (A).W.up h X := by
  apply ((A).W.down_epic h X).cancel.mp
  rw [down_up, ← bedge_down, ← bedge_seq]
  simp only [down_up, bedge_tau]

lemma bsub_graph (f : U.RawEdge P d d X Y) :
    U.bsub P d (bip X Y) (fun i => ((P i).W.eval d).graphSb (f i)) =
      ((A).W.eval d).graphSb (U.bedge P d d X Y f) := by
  rw [AF.graphSb_as_ker, ← bedge_map, ← bedge_map, ← bedge_seq, ← bedge_sub, ← bsub_ker]
  simp only [AF.graphSb_as_ker]
  rfl

lemma bedge_wr (f : U.RawEdge P d d X Y) (Z : (A).N) :
    U.bedge P d d (X ⊗ₒ Z) (Y ⊗ₒ Z)
      (fun i => ((P i).R.activeAt d).wr (f i) (peek i Z)) =
      ((A).R.activeAt d).wr (U.bedge P d d X Y f) Z :=
  (U.brew_wr_map P d X Y f Z).symm

lemma bedge_move (f : U.RawEdge P d d X Y) (m : ∀ i, (P i).S.Move) :
    U.bedge P d d X Y (fun i => ((P i).R.storedAt d).move (m i) (f i)) =
      ((A).R.storedAt d).move (U.bmove P m) (U.bedge P d d X Y f) :=
  (U.brew_move_map P d X Y m f).symm

lemma raw_column (p : U.RawCut P d X) :
    ∃ f : U.RawEdge P d d X X, p = fun i => (f i).range := by
  choose g hg using fun i => (P i).W.column (p i)
  exact ⟨fun i => (P i).W.coeff (g i) d, (funext hg).symm⟩

lemma bsub_mono_ae {p q : U.RawCut P d X} (h : ∀ᶠ i in U.f, p i ≤ q i) :
    U.bsub P d X p ≤ U.bsub P d X q :=
  (U.jar P).sub_mono_ae ((A).W.eval d X) h

lemma bsub_congr_ae {p q : U.RawCut P d X} (h : ∀ᶠ i in U.f, p i = q i) :
    U.bsub P d X p = U.bsub P d X q :=
  (U.jar P).sub_congr_ae ((A).W.eval d X) h

lemma bedge_congr_ae {f g : U.RawEdge P d c X Y} (h : ∀ᶠ i in U.f, f i = g i) :
    U.bedge P d c X Y f = U.bedge P d c X Y g :=
  (U.jar P).map_congr_ae ((A).W.eval d X) ((A).W.eval c Y) h

variable [ExtensionKit.{0,0}]

lemma bsub_cyl (p : U.RawCut P d X) (Z : (A).N) :
    U.bsub P d (X ⊗ₒ Z) (fun i => (P i).R.cyl (peek i Z) (p i)) =
      (A).R.cyl Z (U.bsub P d X p) := by
  obtain ⟨f, rfl⟩ := U.raw_column P d X p
  rw [bsub_range, Running.cyl_range, ← bedge_wr, ← bsub_range]
  simp only [Running.cyl_range]

lemma bsub_move (p : U.RawCut P d X) (m : ∀ i, (P i).S.Move) :
    U.bsub P d X (fun i => (P i).R.moveSb (m i) (p i)) =
      (A).R.moveSb (U.bmove P m) (U.bsub P d X p) := by
  obtain ⟨f, rfl⟩ := U.raw_column P d X p
  rw [bsub_range, Running.moveSb_range, ← bedge_move, ← bsub_range]
  simp only [Running.moveSb_range]

end OAI.NumberTheory.Langlands.UFrame
