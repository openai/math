module
public import OAI.NumberTheory.ShaAV.Line.Product
import OAI.NumberTheory.ShaAV.PV.Biforms
import OAI.NumberTheory.ShaAV.Line.Separate

/-!
# Full embeddings are preserved by products
-/

public section

namespace SAV.PV

theorem Full.prod {X Y : PV} (hx : X.Full) (hy : Y.Full) :
    (X.prod Y).Full := by
  apply full_of_Γ_le
  intro d f hf
  have h₁ (y : Y) : (fun x => f (x, y)) ∈ X.forms d := by
    have h := Line.comp_mem hf ((Reg.id X).pair (Reg.const X Y y))
    simpa only [id_eq, map_pow, pull_prod_hyper_left, hx.Γ_eq, Function.comp_def] using h
  have h₂ (x : X) : (fun y => f (x, y)) ∈ Y.forms d := by
    have h := Line.comp_mem hf ((Reg.const Y X x).pair (Reg.id Y))
    simpa only [id_eq, map_pow, pull_prod_hyper_right, hy.Γ_eq, Function.comp_def] using h
  refine SetLike.le_def.mp (Submodule.span_le.mpr ?_)
    (mem_span_mul_separate _ _ f h₁ h₂)
  rintro _ ⟨_, hs, _, ht, rfl⟩
  exact X.prod_mem Y hs ht

end SAV.PV
