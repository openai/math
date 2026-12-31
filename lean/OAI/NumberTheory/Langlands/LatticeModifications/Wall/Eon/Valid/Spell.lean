module

public import OAI.NumberTheory.Langlands.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Quay

/-!
# Single-slot spelling from universal lease
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Eon.Valid
variable {R : Roster} {S : Shape R} {a : ℕ} {q q' q'' : Eon}
variable (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q') (i : R.I)

open Shape
variable {A : R.Alg}

abbrev sign (h : q.Valid S a) := S.lease q.t h.fits (S.coreIncl a)

lemma sign_safe (h : q.Valid S a) : S.Safe q.t q.m (S.coreIncl a) :=
  ⟨a,h.safe,S.withinCores_incl _⟩

def spell (h : q.Valid S a) (i : R.I) : h.sign ⟶ h.piece i where
  app d := ⟨(((S.coreQuay q.t q.m a).app d.val.1).1 i, d.val.2),
    congrFun (congrArg Prod.fst d.2) i⟩
  naturality _ _ := rfl

lemma spell_equivariant :
    (S.deliver h.fits h.sign_safe).Equivariant (h.ppAct i) (GD.refl _) (h.spell i) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

local instance : IsIso (S.coreQuay q.t q.m a) :=
  inferInstanceAs (IsIso (S.quay q.t q.m (S.coreSlots a)))

variable [Subsingleton R.I]

private def sym {X : R.I → Type} (i : R.I) (x : X i) (j : R.I) : X j :=
  Subsingleton.elim i j ▸ x

lemma spell_surj (d : h.piece i A) : ∃ z, (h.spell i).app z = d := by
  let x := (S.run h.fits).app d.val.2
  let y : S.hall (fun i => uBranch.piece R.p R.k R.σ
      (S.profile i).word a q.t q.m) A :=
    (sym i d.val.1, x.2)
  let z := (inv (S.coreQuay q.t q.m a)).app y
  have hz : (S.coreQuay q.t q.m a).app z = y := by
    unfold z; rw [← comp_app]; simp
  refine ⟨⟨(z,d.val.2),?_⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
  · refine Prod.ext (funext fun j => ?_) (congrArg Prod.snd hz :)
    obtain rfl := Subsingleton.elim i j
    exact (congrArg (uBranch.project ..).app (congrFun (congrArg Prod.fst hz) i)).trans d.property
  · exact congrFun (congrArg Prod.fst hz) i

lemma spell_inj : Function.Injective ((h.spell i).app (A := A)) := by
  intro x y hxy
  have he := congrArg Subtype.val hxy
  have k : x.val.2 = y.val.2 := (congrArg Prod.snd he :)
  refine Subtype.ext (Prod.ext (app_injective (S.coreQuay q.t q.m a)
    (Prod.ext (funext fun j => ?_) ?_)) k)
  · obtain rfl := Subsingleton.elim i j
    exact congrArg Prod.fst he
  · exact (congrArg Prod.snd ((x.2.trans (congrArg _ k)).trans y.2.symm) :)

instance : IsIso (h.spell i) :=
  (Space.isIso_iff_bijective _).mpr fun _ => ⟨h.spell_inj i, h.spell_surj i⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid
