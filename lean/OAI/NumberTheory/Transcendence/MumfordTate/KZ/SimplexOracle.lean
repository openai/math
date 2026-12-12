module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Simplex
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.EffPoly
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Frac
public import OAI.NumberTheory.Transcendence.Eff.Exact

/-!
# Reduction of KZ relations to the regular simplices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology


open Effective MeasureTheory

@[effect] lemma Eqns.eff_pull :
    Can (INPUT (d n m : ℕ) (p : Eqns n m) (f : PolyMap d n), getE (p.pull f)) := by
  unfold pull PolyMap.ext
  eff

section
variable [ESATheory]

@[effect] lemma Leaf.eff_pull :
    Can (INPUT (d n : ℕ) (l : Leaf n) (f : PolyMap d n), getE (l.pull f)) := by
  unfold pull PolyMap.atX
  esa_eff

@[effect] lemma Leaf.eff_permute :
    Can (INPUT n, INPUT l : Leaf n, INPUT e, getE (l.permute e)) := by
  unfold permute
  eff

end

abbrev Piece := Σ n : ℕ, {l : Leaf n // l.Good}

def Piece.value (p : Piece) : ℂ := p.2.val.simplexIntegral

def simplexAtom (z : ℂ) : ETask := FIND p : Piece, p.value = z

class SimplexOracle : Prop where
  oracle : Can (oracles simplexAtom)

namespace SimplexOracle

local instance : ERep ℂ := PIHull.rep simplexAtom

@[local effect] lemma ops : Can ambientOps := by
  eff_apply PIHull.ops simplexAtom

lemma of_leaf :
    Can (INPUT n, INPUT l : Leaf n, ALL _ : l.Good, getE (l.simplexIntegral : ℂ)) := by
  eff_intro n l h
  eff_apply PIHull.atom simplexAtom _
  eff_use ⟨n, l, h⟩
  · eff
  · rfl

variable [ESATheory]

lemma of_cube :
    Can (INPUT n, INPUT l : Leaf n, ALL _ : l.valid, getE (l.integral : ℂ)) := by
  eff_intro n l h
  rw [Leaf.integral_eq_sum_simplex h, Complex.ofReal_sum]
  eff_have : getE (fun e => ((l.permute e).simplexIntegral : ℂ))
  · eff_intro e
    eff_apply of_leaf n _ (h.permute e).good <;> eff
  eff

variable [PolyAPI]

lemma of_real : Can (INPUT n, SAINPUT f : BoxSpace n → ℝ,
    ALL _ : Integrable f, getE ((∫ x, f x : ℝ) : ℂ)) := by
  eff_intro' n f hf
  eff_obtain k l hl := cubes n f hf
  iterate 2 eff
  rw [hl.2, Complex.ofReal_sum]
  eff_have : getE (fun i => ((l i).integral : ℂ))
  · eff_intro i
    eff_apply of_cube n _ (hl.1 i) <;> eff
  eff

omit [ESATheory] [PolyAPI] in
@[local effect] lemma eff_I : Eff Complex.I := by
  let z : qbar := ⟨_, I_mem_qbar⟩
  have := can_enumerate_complexAlg.of_enumerate z
  change Eff (algebraMap qbar ℂ z)
  eff

lemma of_kz : Can (ALL z, kz z ⟶ₑ getE z) := by
  eff_intro z _
  eff_obtain n f hf := kz.elim z
  · eff
  have e : ((∫ x, (f x).re : ℝ) : ℂ) + (∫ x, (f x).im : ℝ) * Complex.I = z :=
    (integral_re_add_im hf.1).trans hf.2
  rw [← e]
  eff_have := of_real n (fun x => (f x).re) hf.1.re
  · eff
  · esa_eff
  eff_have := of_real n (fun x => (f x).im) hf.1.im
  · eff
  · esa_eff
  eff

lemma of_frac : Can (ALL z, kzFrac z ⟶ₑ getE z) := by
  eff_intro z h
  eff_obtain x y he := h
  rw [he]
  eff_have := of_kz x
  · eff
  eff_have := of_kz y
  · eff
  eff

theorem assemblyStepFracOracle [PIAPI] [SimplexOracle] : FracOracle where
  oracle := by
    eff_apply oracles.reduce _ (PIHull.generated simplexAtom)
    · eff_apply PIHull.oracle
      · eff
      · eff_apply SimplexOracle.oracle
    · eff_apply of_frac

end SimplexOracle
end OAI.NumberTheory.Transcendence.Rect
