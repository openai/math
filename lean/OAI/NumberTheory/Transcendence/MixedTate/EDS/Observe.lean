module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Descend
public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Path
public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Compress
import OAI.NumberTheory.Transcendence.MixedTate.EDS.Sound

/-!
# Conclusion of the word argument
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS

open Curves

namespace T

variable {k : Type} [Field k]

/-- Binary code used to read the top piece. -/
def pack : List Bool → List Bool
  | [] => []
  | false::w => false::true::pack w
  | true::w => false::pack w

lemma read_pack (w) : readIndex (pack w) = (coded w).val := by
  unfold readIndex
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases i <;> simp [pack, coded] at ih ⊢ <;> exact ih

lemma pack_head (w v) : pack w ≠ true :: v := by
  rcases w with _|⟨(_|_),w⟩ <;> simp [pack]

lemma pack_inj (w v) : pack w = pack v ↔ w = v := by
  refine ⟨?_,congrArg _⟩
  induction w generalizing v with
  | nil => rcases v with _|⟨(_|_),v⟩ <;> simp [pack]
  | cons i w ih =>
    cases i <;> rcases v with _|⟨(_|_),v⟩ <;>
      simp [pack,pack_head,Ne.symm (pack_head _ _)] <;>
      exact ih _

def insertCode : T k Bool →ₐ[k] T k Bool :=
  assign (A*B) A

lemma coeff_pack (P : T k Bool) (v) : insertCode P (pack v) = P v := by
  induction P using induct with
  | word w =>
    have : insertCode (W k w) = W k (pack w) := by
      unfold insertCode
      induction w with
      | nil => rw [pack,W_nil,map_one]
      | cons i => cases i <;> simp [pack,W_cons,mul_assoc, *]
    simp [this,pack_inj]
  | _ => simp [*]

theorem observation : Observation := by
  intro k _ _ _ P n hn wave h
  have hp : Homog n P :=
    fun w hw => not_not.mp (fun h' => hw (wave.length w h'))
  have hs : Harmonic (gaps P) := wave.stuffle
  have z : binary P = 0 := by
    by_contra nz
    obtain ⟨r,V,lie,ne,e⟩ := binary_form hn hp h hs nz
    change insertCode V = _ at e
    refine ne (lie.zero_of_ly (fun w hw => ?_))
    rw [← coeff_pack, e, coeff_top, coeff_binary, read_pack, wave.ly _ hw]
    simp
  exact detect_binary h (hp.off (by simp; omega)) hs (fun _ => binary_test z)

end T

theorem Generation.assemblyStep : Generation :=
  T.descent T.observation

theorem Sound.assemblyStep : Sound :=
  sound

end OAI.NumberTheory.Transcendence.MixedTate.EDS
