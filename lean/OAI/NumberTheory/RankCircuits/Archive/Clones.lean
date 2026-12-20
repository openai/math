module
public import OAI.NumberTheory.RankCircuits.Pas.Block.Inside

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA


@[internal] def ditto (k : NF) (S : Obj.{0}) {I : Obj.{0}} (A : k.mat I I) :
    k.mat (S ×ᵢ I) (S ×ᵢ I) :=
  k.bundle (iconst S A)

variable {k : NF} {S I J : Obj.{0}}

/-- Laws of matrix repetition. -/
structure Clones [HFinite I] [HFinite J] (F : k.mat I I → k.mat J J) : Prop where
  one : F 1 = 1
  add (A B) : F (A+B) = F A + F B
  mul (A B) : F (A*B) = F A * F B
  smul (c : k.K) (A) : F (c • A) = c • F A
  entry (A) (i j : J) : (F A) i j = 0 ∨ ∃ a b : I, (F A) i j = A a b
  ht (A) : k.ht (F A) ≤ k.ht A

theorem clones_ditto (k : NF) (S I : Obj.{0}) [s : HFinite S] [i : HFinite I] :
    Clones (k.ditto S (I:=I)) where
  one := by
    standardize
    classical
    convert Pas.bundle_one (S:=S)
  add _ _ := by standardize; exact Pas.bundle_add ..
  mul a b := by
    standardize with s i
    let := Fintype.ofFinite S; let := Fintype.ofFinite I
    convert Pas.bundle_mul (fun _ : S => a) (fun _ => b)
  smul _ _ := by
    standardize; classical
    ext
    simp [Pas.bundle_apply]
  entry _ u v := by
    standardize; classical
    rw [Pas.bundle_apply]
    split
    · exact Or.inr ⟨_,_,rfl⟩
    · exact Or.inl rfl
  ht _ := by
    standardize with s i
    exact Pas.rowHt_bundle (rowHt_nonneg _) (fun _ => le_rfl)

theorem clones_strand (k : NF) (S I : Obj.{0}) [s : HFinite S] [i : HFinite I] :
    Clones (k.strand I (S:=S)) where
  one := k.strand_one _
  add := k.strand_add _
  mul := k.strand_mul _
  smul _ _ := by
    standardize; classical
    ext; simp [Pas.strand_apply]
  entry _ u v := by
    standardize; classical
    rw [Pas.strand_apply]
    split
    · exact Or.inr ⟨_,_,rfl⟩
    · exact Or.inl rfl
  ht _ := by
    standardize with s i
    exact Pas.rowHt_strand ..

variable [i : HFinite I] [j : HFinite J]
variable {F : k.mat I I → k.mat J J}

theorem Clones.comp [HFinite S] {G : k.mat J J → k.mat S S}
    (hh : Clones G) (h : Clones F) :
    Clones (fun A => G (F A)) where
  one := by rw [h.one,hh.one]
  add _ _ := by rw [h.add,hh.add]
  mul _ _ := by rw [h.mul,hh.mul]
  smul _ _ := by rw [h.smul,hh.smul]
  entry A u v := by
    rcases hh.entry (F A) u v with g | ⟨b,c,e⟩
    · exact Or.inl g
    · rw [e]; exact h.entry A b c
  ht _ := (hh.ht _).trans (h.ht _)

theorem Clones.zero (h : Clones F) : F 0 = 0 := by
  have e := h.smul (0 : k.K) 0
  rw [show (0:k.K) • (0 : k.mat I I) = 0 by standardize; exact zero_smul ..] at e
  exact e.trans (by standardize; exact zero_smul ..)

theorem Clones.neg (h : Clones F) (A) : F (-A) = - F A := by
  have e := h.add (-A) A
  rw [show -A + A = 0 by standardize; exact neg_add_cancel _, h.zero] at e
  standardize with e; exact eq_neg_of_add_eq_zero_left e.symm

theorem Clones.scalar (h : Clones F) (c : k.K) :
    F (NF.scalar I c) = NF.scalar J c := by
  rw [NF.scalar,h.smul,h.one]
  rfl

theorem Clones.ok (h : Clones F) {A} (ha : OK A) : OK (F A) := by
  have e := h.entry A
  standardize with ha e
  intro u v
  rcases e u v with h | ⟨b,c,h⟩
  · rw [h]; exact isIntegral_zero
  · rw [h]; exact ha _ _

private theorem full_criterion (A : k.mat I I) :
    Full A ↔ ∃ B : k.mat I I, A * B = 1 ∧ B * A = 1 := by
  standardize with i
  classical
  let := Fintype.ofFinite I
  rw [Matrix.mulVec_injective_iff_isUnit]
  exact isUnit_iff_exists

theorem Clones.full (h : Clones F) {A} (ha : Full A) : Full (F A) := by
  obtain ⟨B,e,e'⟩ := (full_criterion A).mp ha
  exact (full_criterion _).mpr ⟨F B, by rw [← h.mul,e,h.one], by rw [← h.mul,e',h.one]⟩

/-- Transfer scalar clearing. -/
@[internal] def passes {I J : Obj.{0}} (A : k.mat I I) (B : k.mat J J) :=
  ★(∀ d c, Clear A d c → Clear B d c)

theorem Clones.passes (h : Clones F) (A) : NF.passes A (F A) := by
  have t (d : k.K) : (OK (d • A) → OK (d • F A)) ∧ NF.ht (d • F A) ≤ NF.ht (d • A) := by
    rw [← h.smul]; exact ⟨h.ok,h.ht _⟩
  standardize with t
  intro d c g
  exact ⟨g.ne,g.whole,(t d).1 g.integral,g.house,(t d).2.trans g.row⟩

theorem Clones.price (h : Clones F) (A) : NF.price (F A) ≤ NF.price A := by
  have t := h.passes A
  standardize with i t
  exact le_of_forall_gt_imp_ge_of_dense (fun c hc =>
    (rowPrice_exists hc).elim fun d g => (t d c g).rowPrice_le)

theorem Clones.total {P : Obj.{0}} [p : HFinite P] [n : Nonempty P] (h : Clones F)
    {A : P ⟶ᵢ k.mat I I} {B : P ⟶ᵢ k.mat J J} (e : ∀ t, B t = F (A t)) :
    NF.total B ≤ NF.total A := by
  have ht (t : P) : NF.passes (A t) (B t) := e t ▸ h.passes (A t)
  standardize with i p n ht
  exact le_of_forall_gt_imp_ge_of_dense (fun c hc =>
    (commonPrice_exists hc).elim fun d g => commonPrice_le (fun t => ht t d c (g t)))

theorem ditto_comm (A : k.mat I I) (B : k.mat J J) :
    k.ditto J A * k.strand I B = k.strand I B * k.ditto J A := by
  standardize with i j
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  symm
  convert Pas.strand_slide B (fun _ => A) (fun _ => A) (fun _ _ _ => rfl)

end OAI.NumberTheory.RankCircuits.Square.NF
