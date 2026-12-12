module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.FExtraction
public import OAI.NumberTheory.Transcendence.Modularity.LLC.FSlices

/-! # Functions case
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing


open Nat (Primes)
open CategoryTheory

namespace Frames

variable {q : Primes} {d : ℕ} (F : Frames q d)

private def const : F.Family Unit (ModuleCat.{0} ℂ) where
  obj _ := ModuleCat.of ℂ ℂ
  map := fun _ _ => fun _ => 𝟙 _
  identity := fun _ => rfl
  compose := fun _ _ _ _ => fun _ _ => Category.id_comp _
  iso := fun _ => fun _ => inferInstance

private def scal : (ModuleCat.{0} ℂ)ᵒᵖ ⥤ ModuleCat.{0} ℂ where
  obj _ := ModuleCat.of ℂ ℂ
  map _ := 𝟙 _

/-- Simple criterion for the functions assertion of supersingular
glue from an away frame system. -/
theorem functions [JLSingle]
    (hs : ∀ f : NF 0, (f.away {q}).IsSmooth)
    (G : F.Good) [Nonempty F.Pt]
    (A : ∀ x : F.Pt, Nonempty (Arithmetic x.stab))
    (s : DSys q d)
    (slice : ∀ m, s.V m ≃ₗ[ℂ] (F.X m → ℂ))
    (act : ∀ {m n} {g : Away q} (r : Reach m n g) (v) (x : F.X n),
      slice n (s.act r v) x = slice m v (F.move r x)) :
    FunctionsGlue q (s.colim.pull (MonoidHom.inl _ _)) := by
  have : Nonempty F.Orbit := Nonempty.map orbit inferInstance
  apply functionsGlue_of hs (fun i : F.Orbit => i.out.stab) (fun i => (A i.out).some)
  let S := (s.colim.pull (MonoidHom.inl _ _)).pull (MonoidHom.fst _ Unit)
  let L : F.const.Slices scal s S.ρ :=
    { plain := fun _ => rfl
      slice := fun m => (slice m).toLinearMap
      bij := fun m => (slice m).bijective
      act := fun r => act r
      extra := fun i ⟨⟩ v => ⟨v,(DFunLike.congr_fun (map_one S.ρ) (s.incl i v)).symm,fun _ => rfl⟩ }
  intro f
  exact ⟨((L.fibered default G).decompose G (hs f)).some.toLinearEquiv⟩

end Frames

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
