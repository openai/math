module

public import OAI.NumberTheory.Langlands.AG.RealCoeff
public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.LinePic

/-!
# Ordinary degrees with real Picard factors
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel

open AG Space CategoryTheory

variable {k : Type} [Field k] {X Y : Space k}

abbrev Fee (X : Space k) := RealCoeff (Pic X)

def issue (L : QC.Line X) : Fee X := RealCoeff.of L.cls

def send (f : X ⟶ Y) : Fee Y →ₗ[ℝ] Fee X :=
  RealCoeff.map (Pic.pull f)

lemma send_issue (f : X ⟶ Y) (L : QC.Line Y) :
    send f (issue L) = issue (L.pull f) := RealCoeff.map_of _ _

@[elab_as_elim]
lemma fee_induction {motive : Fee X → Prop} (x : Fee X)
    (line : ∀ L, motive (issue L))
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (r : ℝ) x, motive x → motive (r • x)) : motive x :=
  RealCoeff.inductionOn x (fun p => Pic.inductionOn p line) add smul

lemma send_comp {Z} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Fee Z) :
    send (f ≫ g) x = send f (send g x) := by
  induction x using fee_induction with
  | line => rw [send_issue, send_issue, send_issue]; rfl
  | add x y a b => rw [map_add,map_add,map_add,a,b]
  | smul r x a => rw [map_smul,map_smul,map_smul,a]


variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k] [Good X] [Good Y]

def debit (d : CH X →ₗ[ℚ] ℝ) : Fee X →ₗ[ℝ] (CH X →ₗ[ℚ] ℝ) :=
  RealCoeff.lift (AddMonoidHom.mk'
    (Pic.lift (fun L => d.comp ((A.cap (𝟙 X)) (c1 L)))
      (fun _ _ e => by rw [c1_iso e]))
    (by
      intro x y
      induction x; induction y
      rw [← QC.Line.cls_mul,Pic.lift_cls,Pic.lift_cls,Pic.lift_cls,c1_mul,map_add]
      exact LinearMap.comp_add ..))

lemma debit_issue (d : CH X →ₗ[ℚ] ℝ) (L : QC.Line X) :
    debit d (issue L) = d.comp ((A.cap (𝟙 X)) (c1 L)) := by
  rw [debit,issue,RealCoeff.lift_of]
  rfl

def tax : List (Fee X) → CH X →ₗ[ℚ] ℝ
  | [] => (Algebra.linearMap ℚ ℝ).comp (chDeg X)
  | x :: l => debit (tax l) x

lemma tax_nil (z : CH X) : tax [] z = (chDeg X z : ℝ) := rfl

lemma tax_issue (L : QC.Line X) (l) (z) :
    tax (issue L :: l) z = tax l ((A.cap (𝟙 X)) (c1 L) z) := by
  rw [tax,debit_issue]; rfl

lemma tax_issues (ls : List (QC.Line X)) (z) :
    tax (ls.map issue) z = (chDeg X ((ls.map c1).prod.eval z) : ℝ) := by
  rw [← A.cap_id]
  induction ls generalizing z with
  | nil => rw [List.map_nil, List.map_nil, tax_nil, List.prod_nil,map_one]; rfl
  | cons L ls ih =>
    rw [List.map_cons, List.map_cons,tax_issue,List.prod_cons,mul_comm,map_mul,ih]
    rfl

lemma tax_add (x y : Fee X) (l) (z) :
    tax ((x + y) :: l) z = tax (x :: l) z + tax (y :: l) z := by
  rw [tax,tax,tax,map_add]; rfl

lemma tax_smul (r : ℝ) (x : Fee X) (l) (z) :
    tax ((r • x) :: l) z = r • tax (x :: l) z := by
  rw [tax,tax,map_smul]; rfl

lemma tax_push [Good (pt k)] {f : Y ⟶ X} (hf : BProper f) (hx : BProper (toPt X))
    (ls) (z) :
    tax ls (push f z) = tax (ls.map (send f)) z := by
  induction ls generalizing z with
  | nil =>
    rw [List.map_nil, tax_nil, tax_nil,chDeg,chDeg,
      LinearMap.comp_apply, push_push_eq hf hx (Subsingleton.elim .. : _ = toPt Y)]
    rfl
  | cons x ls ih =>
    rw [List.map_cons]
    induction x using fee_induction with
    | line =>
      rw [tax_issue,send_issue,tax_issue,c1_pull,A.cap_pull,A.cap_push hf,
        Category.id_comp,Category.comp_id,ih]
    | add _ _ a b => rw [tax_add,map_add,tax_add,a,b]
    | smul _ _ a => rw [tax_smul,map_smul,tax_smul,a]

lemma tax_shift (L : QC.Line X) (x : Fee X) (l) (z) :
    tax (x :: issue L :: l) z = tax (issue L :: x :: l) z := by
  rw [tax_issue]
  induction x using fee_induction with
  | line M =>
    rw [tax_issue,tax_issue,tax_issue]
    have h := congrArg (fun a => tax l (A.cap (𝟙 X) a z)) (mul_comm (c1 L) (c1 M))
    rw [map_mul,map_mul] at h
    exact h
  | add _ _ a b => rw [tax_add,tax_add,a,b]
  | smul _ _ a => rw [tax_smul,tax_smul,a]

lemma tax_append_add (l l') (x y : Fee X) (z) :
    tax (l ++ (x + y) :: l') z =
      tax (l ++ x :: l') z + tax (l ++ y :: l') z := by
  induction l generalizing z with
  | nil => exact tax_add ..
  | cons u _ ih =>
    simp only [List.cons_append]
    induction u using fee_induction with
    | line => rw [tax_issue,tax_issue,tax_issue,ih]
    | add _ _ a b => rw [tax_add,tax_add,tax_add,a,b,add_add_add_comm]
    | smul _ _ a => rw [tax_smul,tax_smul,tax_smul,a,smul_add]

lemma tax_append_smul (l l') (r : ℝ) (x : Fee X) (z) :
    tax (l ++ (r • x) :: l') z = r • tax (l ++ x :: l') z := by
  induction l generalizing z with
  | nil => exact tax_smul ..
  | cons u _ ih =>
    simp only [List.cons_append]
    induction u using fee_induction with
    | line => rw [tax_issue,tax_issue,ih]
    | add _ _ a b => rw [tax_add,tax_add,a,b,smul_add]
    | smul _ _ a => rw [tax_smul,tax_smul,a,smul_comm]


lemma tax_perm {l l' : List (Fee X)} (h : l.Perm l') :
    tax l = tax l' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [tax,tax,ih]
  | trans _ _ a b => exact a.trans b
  | swap x y l =>
    ext z
    induction x using fee_induction with
    | line => exact tax_shift ..
    | add u v a b => rw [tax_add, ← a, ← b]; exact tax_append_add [y] _ _ _ _
    | smul r u a => rw [tax_smul, ← a]; exact tax_append_smul [y] _ _ _ _

lemma tax_zero {ls : List (Fee X)} (h : 0 ∈ ls) : tax ls = 0 := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  ext z
  simpa using tax_append_smul l r 0 0 z

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
