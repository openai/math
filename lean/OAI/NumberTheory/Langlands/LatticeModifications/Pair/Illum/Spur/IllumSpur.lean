module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Track
public import OAI.NumberTheory.Langlands.Probe.MonCube
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-! # Slicing along one axis -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Probe _root_.CategoryTheory

namespace Spur

variable {σ : Type} (d : σ → ℕ) (z : σ → ℚ) (i : σ)
local notation "D" => one (d i)

abbrev level (q : Unit → ℚ) := z + axis i (q ())

section
open scoped Classical
variable {x y w : Unit → ℚ}

def thread (f : Monom D x y) : Monom d (level z i x) (level z i y) :=
  Monom.along d i (f.pow ()) (f.nonneg ()) _ _ (by
    rw [f.degree]
    change axis i (y () - x ()) = _
    rw [map_sub, level, level, add_sub_add_left_eq_sub])

lemma tid : thread d z i (Monom.id _ x) = Monom.id _ _ := by
  ext j
  obtain rfl|h := eq_or_ne j i <;> simp [thread, *]

lemma tcomp (f : Monom D x y) (g : Monom D y w) :
    thread d z i (f.comp g) = (thread d z i f).comp (thread d z i g) := by
  ext j
  obtain rfl|h := eq_or_ne j i <;> simp [thread, *]

end

def mono : MonoLine ℚ D ⥤ MonoLine ℚ d where
  obj x := ⟨level z i x.level⟩
  map := thread d z i
  map_id _ := tid ..
  map_comp := tcomp d z i

lemma square (x : Unit → ℚ) {h : ℚ} (hh : 0 ≤ h) :
    monCube D x () hh ⋙ mono d z i = monCube d (level z i x) i hh := by
  apply MonoLine.functor_ext
  · intro s
    change level z i (Koszul.level D x () h s) = Koszul.level d (level z i x) i h s
    simp only [Koszul.level,level,Pi.add_apply,axis_here,map_add,add_assoc]
    rfl
  · intro s t f
    funext j
    change (thread d z i _).pow j = _
    obtain e|ne := eq_or_ne j i
    · subst j
      rw [thread, Monom.along_pow_here,monCube_pow_here]
      exact monCube_pow_here D x () hh f
    rw [thread, Monom.along_pow_away _ _ _ _ _ _ _ ne,monCube_pow_away _ _ _ _ _ ne]

abbrev line : Line ℚ D ⥤ Line ℚ d := QFree.map (mono d z i)

lemma kos (x : Unit → ℚ) {h : ℚ} (hh : 0 ≤ h) :
    koszul D x () hh ⋙ line d z i = koszul d (level z i x) i hh := by
  rw [line,koszul_map_eq,square]
  rfl

open Lab

variable [Finite σ] {I G ι : Type} {M : Machine I}

@[instance_reducible]
def slice (r : Ruler M G (Line ℚ d)) : Ruler M G (Line ℚ D) where
  tag := r.tag ∘ (line d z i).obj
  reel := {
    packet := r.reel.packet ∘ (line d z i).obj
    map f := r.reel.map ((line d z i).map f)
  }


abbrev strip (o v : ι → ℚ) : Stencil Unit ι := ⟨o,fun _ => v⟩

lemma strip_label (o v : ι → ℚ) (q : Unit → ℚ) :
    (strip o v).label q = o + q () • v := by
  have e : q () • Euler.axis () = q := by
    funext j
    cases j
    simp [Euler.axis_eq_single]
  conv_lhs => rw [Stencil.label,← e,map_smul,Stencil.mat_axis]

lemma level_label {s : Stencil σ ι} (q : Unit → ℚ) :
    s.label (level z i q) = s.label z + q () • s.dir i := by
  classical
  have e : axis i (q ()) = q () • Euler.axis i := by
    funext j
    rw [axis_single,Euler.axis_eq_single]
    simp [Pi.single_apply]
  rw [Stencil.label,level,map_add,e,map_smul,Stencil.mat_axis,← add_assoc]
  rfl

lemma cal [AddCommGroup G] {e : Edict M G ι}
    {r : Ruler M G (Line ℚ d)} {s : Stencil σ ι} (k : r.Calibrated e s) :
    (slice d z i r).Calibrated e (strip (s.label z) (s.dir i)) where
  accepts _ := k.accepts _
  go f := k.go ((line d z i).map f)
  id l := ((line d z i) ⋙ k.pencil.f).map_id _
  comp := ((line d z i) ⋙ k.pencil.f).map_comp
  rank x := k.rank _
  add := inferInstanceAs (((line d z i) ⋙ k.pencil.f).Additive)
  label x := (k.label _).trans ((level_label z i _).trans (strip_label _ _ _).symm)
  koszul x j _ hh := by
    cases j
    change e.program.test.null (Cube.tot ((koszul D x () hh ⋙ line d z i) ⋙ k.pencil.f))
    erw [kos]
    exact k.koszul _ i hh

end Spur

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
