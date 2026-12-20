/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Resonate
public import OAI.NumberTheory.RankCircuits.Harp.Leash

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Harp

open ScaleSeq

/-- Working scale beyond all tilt powers. -/
@[trop_unfold] abbrev bass := Scale.of S (by trop)

variable {E : EC.Env} {I : Obj.{0}}

/-- Slants for tilt propagation. -/
def BassMod (v : Slant I) := ∀ b i, bass.Mod (v b i)

/-- Flaw coefficient. -/
@[internal] def syllable (E : EC.Env) (v : Slant I) (i : I) : Line E :=
  ★(fun p => (v p.1 i : _))

theorem dyed_syllable (v : Slant I) (i) : Dyed (tileColor E) (syllable E v i) := by
  standardize; exact fun p q e => by simp only [e]

theorem BassMod.soft_syllable (E : EC.Env) {v : Slant I} (h : BassMod v) (i) :
    Soft (syllable E v i) := by
  intro p
  have b : NF.weil (syllable E v i p) ≤ |(v (ifst p) i : ℝˢ)| := by
    standardize
    rw [ht_intCast, ← Real.log_abs]
    exact Real.log_le_self (abs_nonneg _)
  trop [h (ifst p) i]

theorem BassMod.counts {v : Slant I} (h : BassMod v) :
    ∃ L : Counts I, (∀ i, bass.Mod (L i)) ∧
      ∀ b i, |(v b i : ℝˢ)| + 1 ≤ L i := by
  obtain ⟨u,m,p,f⟩ := Legal.exists_mod_bound
    (f:=fun a : Tile ×ᵢ I => (v (ifst a) (isnd a) : ℝˢ)) (by legal) (fun _ => h _ _)
  obtain ⟨n,g,k⟩ : ∃ n : ℕˢ, u+1 ≤ n ∧ (n:ℝˢ) ≤ u+1+1 := by
    standardize with p; exact ⟨_,Nat.le_ceil _,(Nat.ceil_lt_add_one (by linarith)).le⟩
  let L := iconst I n
  have e i : L i = n := by unfold L; standardize; rfl
  refine ⟨L,fun i => by rw [e]; trop, fun b i => ?_⟩
  specialize f (ipair b i)
  rw [ifst_ipair,isnd_ipair] at f
  rw [e]; exact (add_le_add f le_rfl).trans g

namespace Pool

variable (P : Pool E I)

@[internal] def accent (v : Slant I) : Book E I :=
  opack fun i => syllable E v i * tiltLine (P.root i)

@[simp] theorem accent_apply (v i) : P.accent v i = syllable E v i * tiltLine (P.root i) := by
  standardize; rfl

theorem flaw_eq (v) :
    P.flaw v = tiltLine (P.rod v) - chant (P.accent v) := by
  standardize; rfl

end Pool
end Harp

namespace Archive

open Arena Dynamo Harp
open Pool ScaleSeq
variable {I : NSA.Obj.{0}}

/-- Condition for propagating tilt: resonance at gS plus exact pass on the
root axis leashes, with rates low enough. -/
structure Bass (z : Archive) [z.Ukulele] (P : Pool z.E I) (X : z.Z.Pt) : Prop
    extends z.Resonates gS P X where
  tiny (i : I) : bass.Tiny (P.rate i)
  pass (i : I) : z.TiltPass (P.root i) X

end Archive
end OAI.NumberTheory.RankCircuits
