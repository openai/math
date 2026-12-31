module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Night
import OAI.NumberTheory.Langlands.Host
public import OAI.NumberTheory.Langlands.LatticeModifications.Return
import OAI.NumberTheory.Langlands.LatticeModifications.Whisper

/-! # Silent song at a fixed string -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
open FieldSetup Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}

set_option backward.isDefEq.respectTransparency.types false in
lemma hush (x : q.String false) :
    ∀ᶠ D in atMultiple, ∀ b, 2 ≤ b → Hush q x b D := by
  obtain ⟨X,rfl⟩ := Tags.Framed.string_surjective x
  let M := Marks.left q.shape
  let r : (i : M.Atom) → S.Bank i.1 (FrameC p) := fun i =>
    M.casesAtom i
      (fun s k w => X.bank ((q.profile false).seat ((desk_eq s) ▸ w)))
      (fun h => by simp [M] at h)
  filter_upwards [eventually_all.mpr fun i => S.silence (r i)] with D h b hb
  choose sig term t using fun i => h i b hb
  refine ⟨sig,term,?_⟩
  filter_upwards [eventually_all.mpr t] with t ht P hlat haux k w
  rw [P.frame_eq_bank]
  refine (ht (M.usual (desk _) k w)).of_matches ?_
  cases k with
  | none => exact P.matches_main_bank X _ (hlat _) (hlat _)
  | some i => exact P.matches_aux_bank X _ (fun _ => haux _)

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

