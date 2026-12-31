module
public import OAI.NumberTheory.Langlands.LatticeModifications.Scan
public import OAI.NumberTheory.Langlands.UFrame.BasinOre
public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.AcToCategory

/-! Creating a Feed (Mine) from raw attachments and scan detection. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open LatticeModifications Filter DG _root_.CategoryTheory

variable {I : Type} (U : UFrame I) (P : I → Cloud)
  [Serre.Available.{0}] [Brew]

structure Canoe (G : Graph) where
  obj : (U.brew P).N → G.Obj
  send (X Y) (f : U.Shaft P X Y) : G.edge (obj X) (obj Y)

namespace Canoe

variable {U P} {G : Graph} (x : Canoe U P G)
  {T : Type*} [Category* T] {A : Ac}
  (w : ℝ) (R : Roll G T A)

structure Dock (t : T) where
  mine : U.Mine P w A
  iso (X) : R.obj (x.obj X) t ≅ mine.obj X
  fac (X Y f) : R.stroke (x.send X Y f) t ≫ (iso Y).hom =
    (iso X).hom ≫ (mine.send X Y f).cat

variable {C : TriCat.{0}} (y : G.Rep C)

structure Launch : Prop where
  aid (X) : y.map (x.send X X (fun _ ↦ Langlands.aid _)) = 𝟙 _
  seq (X Y Z f g) :
    y.map (x.send X Z (fun i ↦ Mor.seq (f i) (g i))) =
      y.map (x.send X Y f) ≫ y.map (x.send Y Z g)
  add (X Y f g) :
    y.map (x.send X Y (fun i ↦ f i + g i)) =
      y.map (x.send X Y f) + y.map (x.send X Y g)
  respects (X Y f g) : U.shaft P w X Y f = U.shaft P w X Y g →
    y.map (x.send X Y f) = y.map (x.send X Y g)
  inv (X f) : (U.bmat P X X f).IsIso → IsIso (y.map (x.send X X f))

variable {x y w R}

@[expose] def Launch.mine (h : x.Launch w y) : U.Mine P w C.ac where
  obj X := C.pack (y.obj (x.obj X))
  send X Y f := C.packMor (y.map (x.send X Y f))
  aid := h.aid
  seq := h.seq
  add := h.add
  respects := h.respects
  inv X f h' := (h.inv X f h').out


theorem launch {s : Scan y R} {l : Filter T}
    (a : s.Detects l) (h : ∀ᶠ t in l, Nonempty (x.Dock w R t)) :
    x.Launch w y := by
  constructor
  · intro X
    apply a.eq
    filter_upwards [h, a.live (x.obj X)] with t ⟨D⟩ b
    refine ⟨_, a.stroke _ b b, ?_⟩
    have e : R.stroke (x.send X X (fun _ ↦ Langlands.aid _)) t = 𝟙 _ := by
      rw [← cancel_mono (D.iso X).hom, D.fac, D.mine.aid]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    rw [e]
    exact a.refl b
  · intro X Y Z f g
    apply a.eq
    filter_upwards [h, a.live (x.obj X), a.live (x.obj Y), a.live (x.obj Z)]
      with t ⟨D⟩ b c d
    refine ⟨_, a.stroke _ b d, ?_⟩
    have e : R.stroke (x.send X Z (fun i ↦ Mor.seq (f i) (g i))) t =
        R.stroke (x.send X Y f) t ≫ R.stroke (x.send Y Z g) t := by
      rw [← cancel_mono (D.iso Z).hom, D.fac, Category.assoc, D.fac,
        ← Category.assoc (R.stroke _ _), D.fac, Category.assoc, D.mine.seq]
      rfl
    rw [e]
    exact a.seq (a.stroke _ b c) (a.stroke _ c d)
  · intro X Y f g
    apply a.eq
    filter_upwards [h, a.live (x.obj X), a.live (x.obj Y)] with t ⟨D⟩ b c
    refine ⟨_, a.stroke _ b c, ?_⟩
    have e : R.stroke (x.send X Y (fun i ↦ f i + g i)) t =
        R.stroke (x.send X Y f) t + R.stroke (x.send X Y g) t := by
      rw [← cancel_mono (D.iso Y).hom, D.fac, Preadditive.add_comp, D.fac, D.fac,
        ← Preadditive.comp_add, D.mine.add]
    rw [e]
    exact a.add (a.stroke _ b c) (a.stroke _ b c)
  · intro X Y f g he
    apply a.eq
    filter_upwards [h, a.live (x.obj X), a.live (x.obj Y)] with t ⟨D⟩ b c
    refine ⟨_, a.stroke _ b c, ?_⟩
    have e : R.stroke (x.send X Y f) t = R.stroke (x.send X Y g) t := by
      rw [← cancel_mono (D.iso Y).hom, D.fac, D.fac, D.mine.respects _ _ _ _ he]
    rw [e]
    exact a.stroke _ b c
  · intro X f hf
    apply a.iso
    filter_upwards [h, a.live (x.obj X)] with t ⟨D⟩ b
    refine ⟨_, a.stroke _ b b, ?_⟩
    have : IsIso (D.mine.send X X f).cat := ⟨D.mine.inv _ _ hf⟩
    rw [← Category.comp_id (R.stroke _ _), ← (D.iso X).hom_inv_id,
      ← Category.assoc, D.fac]
    infer_instance

end Canoe

end OAI.NumberTheory.Langlands.Reservoir
