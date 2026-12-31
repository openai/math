module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Alignment
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Nest.TailActive.Turnout
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Nest.Lap

/-!
# Both ordinary alignments and CM mode
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack.Alignment

open Anchor FieldSetup Scope Tori
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

variable (h : Alignment l a)

private lemma tail : (h.nest false).TailActive h.m :=
  ⟨h.balanced false, by
    change _ = (a.arr false).part (h.active false) false ++
      (a.arr false).part (h.active false) true
    rw [h.part, h.part]
    exact h.grouped, h.pos, h.inv, rfl⟩

lemma spun (front : Bool) : (h.nest front).Spun := by
  cases front
  · exact h.tail.spun
  · exact h.front_spun

lemma shines (front : Bool) {β} (full : FullTag β) (k : ℤ) {z : S.Timbre p}
    (leg : ∀ i, z (.inl i) =
      if h.active front i then Tag.residual p _ else Tag.F k β)
    (aux : ∀ j, z (.inr j) = β) : (h.nest front).Shines z := by
  apply Nest.Shines.lap (-k)
  have lit : ((h.nest front).cue (turned (fun _ => -k) z)).Lit (h.active front) β := by
    refine ⟨full, ?_, aux⟩
    intro i
    change Tag.F (-k) (z (.inl i)) = _
    rw [leg]
    split
    · exact Tag.F_residual ..
    · rw [← Tag.F_add, neg_add_cancel, Tag.F_zero]
  cases front
  · exact h.tail.shines lit
  · exact h.front_shines lit

private lemma cycle (l : S.Scope p) (a : S.QuakeShape)
    (n : ℕ) (x : Cochar S.n S.Emb) :
    (((l.dawn a).tags false).twist)^[n] (Coset.mk _ (dg (powv pu x))) =
      Coset.mk _ (dg (powv pu (shift (l.perm ^ n) x))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', shift_mul, Tags.twist_mk]
    congr 1
    refine (vfrob_dg _ l.perm Witt.Frame.frob).trans ?_
    rw [vfrob_powv]
    congr 2
    apply Units.ext
    change Witt.Frame.frob pu.val = _
    rw [pu_val, map_natCast]

lemma orbit (front : Bool) (i : (a.arr false).profile.Vertex) :
    (((l.dawn a).tags false).twist)^[orderOf l.perm] ((h.cradle front).ref.lat i) =
      (h.cradle front).ref.lat i := by
  rw [path, cycle, pow_orderOf_eq_one, shift_one]

lemma rational (front : Bool) :
    ∀ i, i = 0 ∨ i = h.mid ∨ i = Fin.last _ →
    ((l.dawn a).tags false).twist ((h.cradle front).ref.lat i) =
      (h.cradle front).ref.lat i := by
  intro i hi
  rw [path, ← Function.iterate_one ((l.dawn a).tags false).twist, cycle, pow_one]
  have hd := h.disp_invariant front
  rcases hi with rfl | rfl | rfl
  · rw [exp_start, map_neg, hd]
  · rw [exp_mid]
    split
    · rw [mu_invariant]
    · rw [map_zero]
  · rw [exp_end, map_neg, hd]

end OAI.NumberTheory.Langlands.LatticeModifications.Stack.Alignment
