module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Halves
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.SetDictionary

/-! # Wing support over the source chain -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof

open Langlands
open Langlands.AG Space chain Corr.Recipe Op

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (x y : Step n E)

local notation "fst" => pair.fst p k [x, y] [y, x]

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]

namespace Fold
variable {p k x y} (z : Fold p k x y) (t : Bool)

lemma supported :
    ∃ α : Op (showWing p k x y t ≫ fst), α.post (showWing p k x y t) rfl = z.half t := by
  have a := (Category.assoc ..).trans (route p k x y t)
  have re := ((z.showProp t).comp z.fstProp).rep
  let β := (z.out t).a.thenAs (z.sub t).a rfl
  refine ⟨(seat p k x y).divide a β, ?_⟩
  apply z.strong.injective z.fstProp.rep (show fst ≫ _ = stem .. from rfl)
  dsimp only
  erw [z.combine, thenAs_post _ _ z.pb.proper.rep (z.showProp t) z.fstProp.rep _ _ a (route ..),
    z.strong.then_divide re]
  rfl

end Fold

section Equal

local notation "X" => chain p k [x, x]
local notation "f" => pair.fst p k [x, x] [x, x]
local notation "j" => showWing p k x x true

variable {p k x}

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E] in
lemma equal_iso (hx : x.rank = 1) : IsIso (j ≫ f) := by
  apply PerfectEquiv.isIso (p := p)
  intro A _
  have e (w : wing p k x x true A) := (equal_support hx _).mp ⟨w, rfl⟩
  constructor
  · intro u v h
    exact (Space.mono_iff_injective j).mp inferInstance _
      ((pair.isPullback ..).app_ext h ((e u).symm.trans (h.trans (e v))))
  · intro u
    obtain ⟨a, b, c⟩ := (pair.isPullback ..).exists_app u u rfl
    obtain ⟨w, rfl⟩ := (equal_support hx a).mpr (b.trans c.symm)
    exact ⟨w, b⟩

lemma Fold.diagonal (u : Fold p k x x) : u.half true = Corr.id p k [x, x] := by
  let g := Corr.graphMap (𝟙 X) (Category.id_comp _)
  have := equal_iso (p := p) (k := k) u.rank
  have := paths_zariski (p := p) (k := k) (x := x) (y := x)
  have fac : (j ≫ f) ≫ g = j := by
    apply PerfectLocal.hom_ext p
    intro A _ w
    exact (pair.isPullback ..).app_ext rfl ((equal_support u.rank _).mp ⟨w, rfl⟩)
  have pg : BProper g := by
    rw [← IsIso.inv_hom_id_assoc (j ≫ f) g, fac]
    exact (BProper.iso _).comp (u.showProp true)
  obtain ⟨α, eq⟩ := u.supported true
  have mass := u.r_post (by rw [width_one u.rank rfl (by simp [direct])]; decide)
  rw [← eq, post_post _ (u.showProp true) u.fstProp (.id _) _ _ (Category.comp_id _)] at mass
  erw [Corr.id, Corr.graph, ← A.one_def, ← mass, post_post _ (.iso _) pg u.fstProp.rep _ _
    (congrArg (· ≫ f) fac)]
  simp only [fac, eq]

end Equal

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
