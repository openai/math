module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Zipper
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Action
import OAI.NumberTheory.Langlands.Cube.Triangle

/-!
# Joint packet laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

namespace Zipper

open _root_.CategoryTheory Probe PIT

variable {I σ D ι : Type} [Finite σ] [AddCommGroup D]
variable {M : Machine I} {d : σ → ℕ}

variable (A B : Atlas M d)
variable (e : Edict M D ι) (θ : σ → ℚ →+ Entry I D) (s : Lab.Stencil σ ι)
variable {x y : σ → ℚ} {a b c : σ ⊕ σ → ℚ}

abbrev sheet (a : σ ⊕ σ → ℚ) : Sheet M.N D :=
  A.sheet 0 θ (fst a) * B.sheet 0 θ (snd a)

namespace Couple

open PIT.Program

variable {A B e θ s} (h : Couple A B e θ s)
include h

lemma freshL (z : σ → ℚ) :
    ∀ᶠ i in e.st.U.f, Disjoint ((A.box z).use i) (B.whole i) := by
  filter_upwards [h.disjoint, h.left.footprint z] with i p q using p.mono_left q

lemma freshR (z : σ → ℚ) :
    ∀ᶠ i in e.st.U.f, Disjoint ((B.box z).use i) (A.whole i) := by
  filter_upwards [h.disjoint, h.right.footprint z] with i p q using p.symm.mono_left q

lemma compat (x y : σ → ℚ) :
    Compatible (h.left.packet x) (h.right.packet y) :=
  h.right.compatible (p := h.left.packet x) (h.freshL x) (bundle d y)

lemma ok (a : σ ⊕ σ → ℚ) : e.program.ok (sheet A B θ a) := h.compat _ _

lemma go (f : bundle (both d) a ⟶ bundle (both d) b) :
    e.program.Go false (sheet A B θ a) (sheet A B θ b) (arrow A B f) := by
  induction f using Line.induction with
  | zero => rw [map_zero]; exact .zero (.refl _)
  | add _ _ hi hj => rw [map_add]; exact .add hi hj
  | smul _ _ hi => rw [map_smul]; exact .smul _ hi
  | edge m =>
    rw [arrow_edge]
    have c x := e.compatible_symm (h.compat x (snd a))
    exact Go.seq (h.compat (fst b) (snd a))
      (Loom.wr h.basic.good (h.left.go _) (h.left.ok _) (h.left.ok _)
        (h.right.ok _) (c _) (c _))
      (.wl (h.right.ok _) (h.right.ok _) (h.left.ok _) (h.right.go _))

lemma rank (a : σ ⊕ σ → ℚ) : PIT.rank M e.st.U (box A B a) = 1 :=
  ((e.packet_parcel (h.left.packet (fst a))).rank_mul
    (e.packet_parcel (h.right.packet (snd a)))).trans
      ((congrArg₂ (· * ·) (h.left.rank _) (h.right.rank _)).trans (mul_one _))

lemma label (a : σ ⊕ σ → ℚ) :
    e.head.lab (sheet A B θ a).tag = s.label (fst a) + s.label (snd a) :=
  (h.basic.heading.label_add _ _ _ _).trans (congrArg₂ (· + ·) (h.left.label _) (h.right.label _))

abbrev packet (a : σ ⊕ σ → ℚ) : e.Packet := ⟨_, h.ok a⟩

def send :
    (bundle (both d) a ⟶ bundle (both d) b) →ₗ[ℚ] (h.packet a ⟶ h.packet b) :=
  (e.program.arrow _ _).comp (arrow A B)

def line : Line ℚ (both d) ⥤ e.Packet where
  obj x := h.packet (Line.level x)
  map {x y} f := h.send (a := Line.level x) (b := Line.level y) f
  map_id x := e.program.arrow_congr _ _ (h.id (Line.level x))
  map_comp {x y z} f g :=
    (e.program.arrow_congr _ _ (h.seq (a := Line.level x) (b := Line.level y)
      (c := Line.level z) f g)).trans (e.program.arrow_comp (h.go _) (h.go _)).symm


instance : h.line.Additive :=
  ⟨fun {x y} f g => map_add (h.send (a := Line.level x) (b := Line.level y)) f g⟩

lemma sliceL (z : σ → ℚ) :
    AxisSum.lineL d d z ⋙ h.line = Edict.actedR h.basic h.left.line
      (x := h.right.packet z) (fun x => h.compat (Line.level x) z) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (e.program.arrow_congr _ _ (h.lineL (x := Line.level x) (y := Line.level y) f z)).trans
    (Edict.whiskR_arrow h.basic (h.compat _ z) (h.compat _ z) (h.left.go _)).symm

lemma sliceR (z : σ → ℚ) :
    AxisSum.lineR d d z ⋙ h.line = acted h.right.line
      (x := h.left.packet z) (fun x => h.compat z (Line.level x)) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (e.program.arrow_congr _ _ (h.lineR (x := Line.level x) (y := Line.level y) f z)).trans
    (whisk_arrow (h.compat z _) (h.compat z _) (h.right.go _)).symm


lemma koszul (a : σ ⊕ σ → ℚ) (i : σ ⊕ σ) {t : ℚ} (ht : 0 ≤ t) :
    e.program.test.null (Cube.tot (Probe.koszul (both d) a i ht ⋙ h.line)) := by
  obtain ⟨x,y,rfl⟩ : ∃ x y, a = Sum.elim x y :=
    ⟨fst a,snd a,by funext u; cases u <;> rfl⟩
  cases i with
  | inr i =>
    erw [← AxisSum.lineR_cube, Functor.assoc, h.sliceR]
    exact h.right.koszul_wl (p := h.left.packet x) (h.freshL x) _ _ ht
  | inl i =>
    erw [← AxisSum.lineL_cube, Functor.assoc, h.sliceL]
    let e₁ := Edict.actedRBraid h.basic h.left.line (x := h.right.packet y)
      (fun z => h.compat (Line.level z) y)
    let e₂ := (Cube.totFunctor _ _).mapIso (Functor.isoWhiskerLeft (Probe.koszul d x i ht) e₁)
    let r := Retract.ofIso e₂
    exact e.program.test.thick_null.retract r
      (h.left.koszul_wl (p := h.right.packet y) (h.freshR y) _ _ ht)

end Couple
end Zipper
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
