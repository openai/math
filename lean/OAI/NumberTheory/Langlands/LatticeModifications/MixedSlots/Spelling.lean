module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Match
import OAI.NumberTheory.Langlands.LatticeModifications.Unseal

/-!
# Mixed ordnance on a given polynomial spelling

Inverse the orientation panel permutation for each block and use Unseal there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall

namespace Piece

variable (w)

/-- Oriented positions identified with panel names. -/
def name (s : w.Face) : (w.shape s).Panel ≃ Σ b, (w.rise b).Panel where
  toFun j := ⟨j.1.1, (w.rise j.1.1).panel (s j.1.1) ⟨j.1.2, j.2⟩⟩
  invFun j := w.panel s j.1 (((w.rise j.1).panel (s j.1)).symm j.2)
  left_inv j := by dsimp only; rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨b, i⟩
    exact congrArg (Sigma.mk b) (((w.rise b).panel (s b)).apply_symm_apply i)

/-- A permission condition on the adjacent panels in crossing slots. -/
def Required (N : Precision (w.shape w.base)) (P : Option ℕ+ → Prop) :=
  ∀ b i x y, ((w.rise b).y i).Adjacent x y →
    P (N ((w.name w.base).symm ⟨b,i,.inl x⟩)) ∧ P (N ((w.name w.base).symm ⟨b,i,.inl y⟩))

end Piece

namespace Stamp

lemma name_perm (d : Stamp w) (j) :
    w.name w.rear (d.rattle.perm j) = w.name w.base j :=
  congrArg (Sigma.mk j.1.1)
    ((d.diadem j.1.1).rattle_perm (d.opens j.1.1) ⟨j.1.2, j.2⟩)

lemma required (d : Stamp w) {P}
    (h : w.Required d.A.N P)
    (b i x y) (hy : ((w.rise b).y i).Adjacent x y) :
    P ((d.signet b).N i (.inl x)) ∧ P ((d.signet b).N i (.inl y)) := by
  let z (j : Σ b, (w.rise b).Panel) := (d.signet j.1).N j.2.1 j.2.2
  have eq (j) : d.A.N ((w.name w.base).symm j) = z j :=
    congrArg z ((w.name w.base).apply_symm_apply j)
  have u := h b i x y hy
  rw [eq, eq] at u
  exact u

lemma exchange_exact (d : Stamp w) (h : w.Required d.A.N (· = none)) :
    d.rattle.Exact d.A.N :=
  fun i => (d.diadem i.1).exchange_exact (d.opens i.1) (d.required h i.1) i.2

end Stamp

namespace Piece

variable (w)

abbrev AtTags {R : Roster} {S : Shape R} {K : FieldOver R.toGround}
    (C : Scene S K) (T : Trait S) (N : Precision S) (t : unitBall K.K) :=
  ∃ e, C.At (T.offset N t e)

/-- Any polynomial spelling of the limit tags at sufficient precision on
exchanged legs is addressable at any floor. -/
theorem spell (t : unitBall l.field.K) (nz : t ≠ 0) (sm : ‖t‖ < 1) :
    ∃ m : ℕ,
      ∀ (T : Trait (w.shape w.base)) (N : Precision (w.shape w.base)),
      AtTags (w.scene w.base w.tags) T N t →
      w.Required N (fun k => ∀ j, k = some j → m ≤ j.val) →
      ∀ n : ℕ, ∃ d : Stamp w,
        d.A.T = T ∧ d.A.N = N ∧ d.t = t ∧ d.floor = n ∧ d.Fits w.tags := by
  choose m ok using fun b => Signet.open_high (g := w.rise b) (z := w.tags b) t
    (fun i => ((w.word b).gallery i i.2).orders)
  refine ⟨Finset.univ.sup m, ?_⟩
  rintro T N ⟨e, read⟩ high n
  let pos := (w.name w.base).symm
  let signet (b) : Signet ((w.key b).scope l) (w.Slots b) := {
    t, nonzero := nz, small := sm
    q i x := T.q (pos ⟨b,i,x⟩)
    vanish _ _ := T.vanishes _
    N i x := N (pos ⟨b,i,x⟩) }
  let tag (j : Σ b, (w.rise b).Panel) := w.tags j.1 j.2.1 j.2.2
  have fit (b) : (signet b).Fits (w.tags b) := by
    intro i x
    refine ⟨e (pos ⟨b,i,x⟩),?_⟩
    have fs (j) : (w.scene w.base w.tags).tag (pos j) = tag j :=
      congrArg tag ((w.name w.base).apply_symm_apply j)
    have h := read (pos ⟨b,i,x⟩)
    rw [fs] at h
    exact h
  have opened b : (signet b).Opens (w.rise b) := by
    refine ok b _ rfl (fit b) (fun i x y h => ?_)
    obtain ⟨a,a'⟩ := high b i x y h
    have le := Finset.le_sup (f := m) (Finset.mem_univ b)
    exact ⟨fun j eq => le.trans (a j eq), fun j eq => le.trans (a' j eq)⟩
  refine ⟨⟨signet, t, fun _ => rfl, opened, n⟩, ?_, ?_, rfl, rfl, fit⟩
  · exact Trait.ext (funext fun j => congrArg T.q ((w.name w.base).symm_apply_apply j))
  · exact funext fun j => congrArg N ((w.name w.base).symm_apply_apply j)

end Piece
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
