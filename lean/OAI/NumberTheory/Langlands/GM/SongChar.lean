module

public import OAI.NumberTheory.Langlands.GM.TracePlay

/-!
# The compression character.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

namespace Shape
variable (s : Shape ι J) {v : J → ℂ} {U : Submodule ℂ (J → ℂ)} {w μ : Weight G}


open LAG

lemma song_char (hs : s.Stable G U) :
    ∃ W : FRep ℂ G, W.Algebraic ∧ ∀ g : G, s.song U g.val = W.char g := by
  let f (g : G) := compress U (s.play g.val)
  have ef (g : G) (v : U) : (f g v).val = s.play g.val v.val :=
    compress_apply U _ _ (hs _ g.property _ v.property)
  let ρ : Representation ℂ G U := {
    toFun := f
    map_one' := LinearMap.ext (fun v => Subtype.ext ((ef 1 v).trans (s.play_one _)))
    map_mul' := fun g h => LinearMap.ext (fun v => Subtype.ext (by
      rw [Module.End.mul_apply, ef, ef, ef, Subgroup.coe_mul, play_mul])) }
  refine ⟨FRep.of ρ, ?_, fun _ => rfl⟩
  change ∀ (x : U) (L : U →ₗ[ℂ] ℂ), Regular ℂ (fun g => L (f g x))
  intro x L
  let ev : Module.End ℂ U →ₗ[ℂ] ℂ := L ∘ₗ LinearMap.applyₗ x
  exact (s.regular_act.linear (ev ∘ₗ compress U ∘ₗ mulVecBilin ℂ ℂ)).comp regular_subtype_val

end Shape
open LAG

lemma cyclic_char {f : Aˣ → ℂ} (W : FRep ℂ G) (h : ∀ g : G, f g.val = W.char g) :
    CyclicOn G f := fun a ha b hb =>
  (h (⟨a,ha⟩ * ⟨b,hb⟩)).trans ((W.char_mul_comm _ _).trans (h _).symm)

lemma char_extend (W : FRep ℂ G) (hw : W.Algebraic) :
    ∃ f, Regular ℂ f ∧ ∀ g : G, f g.val = W.char g := by
  obtain ⟨f,hf,e⟩ := regular_iff_mem.mp hw.regular_char
  exact ⟨f, regular_iff_mem.mpr hf, congrFun e⟩
