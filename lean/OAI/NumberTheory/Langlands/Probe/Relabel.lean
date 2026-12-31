module

public import OAI.NumberTheory.Langlands.Probe.MonCube

/-!
# Relabeling axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe
open CategoryTheory

variable {ι κ ο : Type}

/-- A relabeling identifies target axes with source axes (pull convention). -/
@[ext]
structure Relabel (d : ι → ℕ) (d' : κ → ℕ) where
  e : κ ≃ ι
  dim : ∀ k, d (e k) = d' k

namespace Relabel

variable {d : ι → ℕ} {d' : κ → ℕ} {d'' : ο → ℕ} (F : Relabel d d')

def refl (d : ι → ℕ) : Relabel d d := ⟨Equiv.refl ι, fun _ => rfl⟩

def symm : Relabel d' d where
  e := F.e.symm
  dim i := by rw [← F.dim, F.e.apply_symm_apply]

def trans (F' : Relabel d' d'') : Relabel d d'' where
  e := F'.e.trans F.e
  dim k := (F.dim _).trans (F'.dim k)

@[simp] theorem symm_symm : F.symm.symm = F := rfl
@[simp] theorem trans_symm : F.trans F.symm = refl d := Relabel.ext (Equiv.symm_trans_self F.e)
@[simp] theorem symm_trans : F.symm.trans F = refl d' := F.symm.trans_symm

def coord (k) : Fin (d' k + 1) ≃ Fin (d (F.e k) + 1) :=
  finCongr (by rw [F.dim])

variable {G : Type}

def level (x : ι → G) : κ → G := fun k => x (F.e k)

@[simp] theorem level_apply (x : ι → G) (k) : F.level x k = x (F.e k) := rfl

variable [AddCommGroup G] [LinearOrder G]

@[simps]
def monom {x y : ι → G} (m : Monom d x y) : Monom d' (F.level x) (F.level y) where
  pow k j := m.pow (F.e k) (F.coord k j)
  nonneg _ _ := m.nonneg _ _
  degree k := ((F.coord k).sum_comp _).trans (m.degree (F.e k))

variable [IsOrderedAddMonoid G]

def mono : MonoLine G d ⥤ MonoLine G d' where
  obj x := ⟨F.level x.level⟩
  map m := F.monom m
  map_id _ := Monom.ext rfl
  map_comp _ _ := Monom.ext rfl

@[simp] theorem mono_level (x : MonoLine G d) :
    (F.mono.obj x).level = F.level x.level := rfl

@[simp] theorem mono_pow {x y : MonoLine G d} (m : x ⟶ y) (k j) :
    MonoLine.pow (F.mono.map m) k j = MonoLine.pow m (F.e k) (F.coord k j) := rfl

@[simp] theorem mono_refl : (refl d).mono (G := G) = 𝟭 _ :=
  MonoLine.functor_ext (fun _ => rfl) (fun _ _ _ => rfl)

theorem mono_trans (F' : Relabel d' d'') :
    (F.trans F').mono (G := G) = F.mono ⋙ F'.mono :=
  MonoLine.functor_ext (fun _ => rfl) (fun _ _ _ => rfl)

abbrev line : Line G d ⥤ Line G d' := QFree.map F.mono

theorem line_obj (x : ι → G) : F.line.obj (bundle d x) = bundle d' (F.level x) := rfl

@[simp] theorem line_edge {x y : ι → G} (m : Monom d x y) :
    F.line.map m.edge = (F.monom m).edge := QFree.map_gen F.mono _

theorem line_refl : (refl d).line (G := G) = 𝟭 _ := by rw [line, mono_refl, QFree.map_id]

theorem line_trans (F' : Relabel d' d'') :
    (F.trans F').line (G := G) = F.line ⋙ F'.line := by rw [line, mono_trans, QFree.map_comp]

def ofEqv (d : ι → ℕ) (e : κ ≃ ι) : Relabel d (d ∘ e) := ⟨e, fun _ => rfl⟩

theorem mono_cube (e : κ ≃ ι) (x : ι → G) (k) {h : G} (hh : 0 ≤ h) :
    monCube d x (e k) hh ⋙ (ofEqv d e).mono = monCube (d ∘ e) (x ∘ e) k hh := by
  refine MonoLine.functor_ext (fun s => ?_) (fun s t f => ?_)
  · ext i
    obtain rfl | w := eq_or_ne i k
    · simp only [Functor.comp_obj, mono_level, monCube_level, level_apply, ofEqv, Koszul.level,
        Pi.add_apply, axis_here]
      rfl
    · simp only [Functor.comp_obj, mono_level, monCube_level, level_apply, ofEqv, Koszul.level,
        Pi.add_apply, axis_away w, axis_away (e.injective.ne w)]
      rfl
  · ext i j
    rw [Functor.comp_map, mono_pow]
    obtain rfl | w := eq_or_ne i k
    · simp only [ofEqv, monCube_pow_here]
      rfl
    · simp only [ofEqv, monCube_pow_away _ _ _ _ _ w, monCube_pow_away _ _ _ _ _ (e.injective.ne w)]
      rfl

theorem line_cube_eq (e : κ ≃ ι) (x : ι → G) (k) {h : G} (hh : 0 ≤ h) :
    koszul d x (e k) hh ⋙ (ofEqv d e).line = koszul (d ∘ e) (x ∘ e) k hh := by
  rw [line, koszul_map_eq, mono_cube]
  rfl

theorem line_cube (x : ι → G) (k) {h : G} (hh : 0 ≤ h) :
    HEq (koszul d x (F.e k) hh ⋙ F.line) (koszul d' (F.level x) k hh) := by
  obtain ⟨e, dim⟩ := F
  obtain rfl : d ∘ e = d' := funext dim
  exact heq_of_eq (line_cube_eq _ _ _ _)

end Relabel
end OAI.NumberTheory.Langlands.Probe
