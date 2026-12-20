module

public import OAI.NumberTheory.RankCircuits.PF.Cold
public import OAI.NumberTheory.RankCircuits.QPrice.Operations

/-! Operations on seeds. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

namespace Pattern
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {v : AbsoluteValue K ℝ} {na k} {I : Type} [Fintype I]

def cost (D : Pattern V) (p : QPrice V v na k) : ℝ :=
  p.real D.L (D.asTensor K)

lemma val (D : Pattern V) (p : QPrice V v na k) :
    p.val D.L (D.asTensor K) = ↑(D.cost p) :=
  p.val_eq_real _ (D.nz K)

lemma value_place (D : Pattern V) (p : QPrice S v na k) (g : V → S) :
    value p (D.place K g) = D.cost (p.pull g) :=
  value_pack p _ _

def base (D : Pattern V) : D.Y := D.hits.choose

@[simp] lemma pat_base (D : Pattern V) : D.pat D.base = 1 := D.hits.choose_spec

def pi (D : I → Pattern V) : Pattern V where
  Y := (i : I) → (D i).Y
  L := Layout.pi (fun i => (D i).L)
  pat := tpi (fun i => (D i).pat)
  bit := fun _ => Finset.prod_le_one (fun i _ => (D i).bit _)
  hits := ⟨fun i => (D i).base, by simp⟩


lemma cost_pi (p : QPrice V v na k) (D : I → Pattern V) :
    (pi D).cost p = ∑ i, (D i).cost p := by
  have e : (pi D).asTensor K = tpi (fun i => (D i).asTensor K) := by
    funext x; simp [pi, asTensor, tpi_apply]
  rw [cost,e]
  exact p.real_tpi _ (fun i => (D i).nz K)

def line (a b : V) (k : ℕ) : Pattern V where
  Y := Fin (2^k) × Fin (2^k)
  L := Layout.wire a b _
  pat := wire _ ℕ
  bit := by intro y; unfold wire; split <;> decide
  hits := ⟨(0,0), by simp [wire]⟩

lemma cost_line (p : QPrice V v na k) (a b : V) (n : ℕ) :
    (line a b n).cost p = p.dist a b * (n * log 2) := by
  have e : (line a b n).asTensor K = wire _ K := by
    funext x; simp [line,asTensor,wire]
  apply WithBot.coe_eq_coe.mp
  rw [← val,e]
  simpa [line,Real.log_pow] using p.val_wire a b (Fin (2^n))

variable (D : I → Pattern V)

abbrev Shape := I × ((i : I) → (D i).Y)

def frame (i) (y : (D i).Y) : Shape D :=
  (i, Function.update (fun j => (D j).base) i y)

omit [Fintype I] in lemma fetch (i y) : (frame D i y).2 i = y := by simp [frame]


variable [Nonempty V] [Nonempty I]

def group : Pattern V where
  Y := Shape D
  L := (Layout.atom (Classical.arbitrary V) I).prod (pi D).L
  pat x := if frame D x.1 (x.2 x.1) = x then (D x.1).pat (x.2 x.1) else 0
  bit := by intro x; split; exact (D _).bit _; decide
  hits := by
    let i := Classical.arbitrary I
    exact ⟨frame D i (D i).base, by simp [frame]⟩

lemma local_frame (i) : (D i).L.Local (group D).L (frame D i) := by
  intro v x y h
  refine ⟨Layout.refl .., fun j => ?_⟩
  obtain rfl|hne := eq_or_ne j i
  · simpa [pi,frame]
  · simp [frame,hne]

lemma le_group (p : QPrice V v na k) (i) :
    (D i).cost p ≤ (group D).cost p := by
  rw [← WithBot.coe_le_coe, ← val, ← val]
  have hi : Function.LeftInverse (fun x => x.2 i) (frame D i) := fetch D i
  exact p.val_le_of_pull (local_frame D i) hi.injective (by simp [asTensor,group,frame])

lemma group_le [Fintype V] (p : QPrice V v na k)
    {b : ℝ} (h : ∀ i, (D i).cost p ≤ b) :
    (group D).cost p ≤ b + p.width Finset.univ * log (Fintype.card I) := by
  let block (i : I) (x : Shape D) : K :=
    if frame D i (x.2 i) = x then (D i).pat (x.2 i) else 0

  have e : (group D).asTensor K = ∑ i, block i := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem x.1 (Finset.mem_univ _)]
    · simp [asTensor,group,block]
    · intro i _ hi
      exact ite_eq_right (fun h => hi (congrArg Prod.fst h))
  rw [← WithBot.coe_le_coe, ← val, e, WithBot.coe_add]
  refine p.val_sum_le Finset.univ_nonempty (by simp) (fun i => ?_)
  have hi : p.val (D i).L ((D i).asTensor K) ≤ ↑b := by rw [val]; exact_mod_cast h i
  refine le_trans (p.val_le_of_push (local_frame D i) ?_) hi
  intro x
  rw [Finset.sum_eq_single_of_mem (x.2 i) (Finset.mem_univ _)]
  · exact if_ctx_congr Iff.rfl (fun _ => rfl) (fun _ => rfl)
  · intro y _ hy
    exact ite_eq_right (by rintro rfl; exact hy (fetch D i y).symm)

end Pattern
end OAI.NumberTheory.RankCircuits.PF
