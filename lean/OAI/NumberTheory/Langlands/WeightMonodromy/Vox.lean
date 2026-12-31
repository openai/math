module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.Caliper

/-!
# Virtual echoes

A voxel sensor, or Vox, takes samples in a big coefficient ring R,
returning echoes. We don't require a priori that it factor through
any finite ambient group. Instead we feed probes from finite rank
groups, and get an Echo that depends naturally on the probe.

The elementary length calculus for Echo restricts to Vox captured
by a single probe. We use this to perform rank and intersection
calculations in big rings such as the tensor with A_inf.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN AddGroup

/-- A virtual Echo on R, contravariant in probes from finitely
generated groups. -/
structure Vox (G : Geo finiteKit) (R : Type) [AddCommGroup R] where
  /-- Observe on a probe. -/
  run : {A : Type} → [AddCommGroup A] → [FG A] → (A →+ R) → Echo G A
  comp : ∀ {A D : Type} [AddCommGroup A] [FG A] [AddCommGroup D] [FG D]
    (i : A →+ R) (f : D →+ A), run (i.comp f) = (run i).pull f

namespace Vox

variable {G : Geo finiteKit}
variable {A D : Type} [AddCommGroup A] [FG A] [AddCommGroup D] [FG D]

section Add

variable {R S T : Type} [AddCommGroup R] [AddCommGroup S] [AddCommGroup T]
variable {P Q Z : Vox G R}

/-- Hold pointwise. -/
abbrev Every (r : {A : Type} → [AddCommGroup A] → [FG A] → (A →+ R) → Prop) :=
  ∀ ⦃A : Type⦄ [AddCommGroup A] [FG A] (j : A →+ R), r j

lemma ext (h : Every fun j => P.run j = Q.run j) : P = Q := by
  obtain ⟨p,pc⟩ := P
  obtain ⟨q,qc⟩ := Q
  have : @p = @q := by funext A _ _ j; exact h j
  cases this; rfl

instance : SemilatticeSup (Vox G R) where
  le P Q := Every fun j => P.run j ≤ Q.run j
  le_refl _ _ _ _ _ := le_rfl
  le_trans _ _ _ h k _ _ _ j := le_trans (h j) (k j)
  le_antisymm _ _ h k := ext fun _ _ _ j => le_antisymm (h j) (k j)
  sup P Q := ⟨fun j => P.run j ⊔ Q.run j, fun i f => by rw [P.comp, Q.comp]; rfl⟩
  le_sup_left _ _ _ _ _ _ := le_sup_left
  le_sup_right _ _ _ _ _ _ := le_sup_right
  sup_le _ _ _ h k _ _ _ j := sup_le (h j) (k j)

instance : OrderBot (Vox G R) where
  bot := ⟨fun _ => ⊥, fun _ _ => rfl⟩
  bot_le _ _ _ _ _ := bot_le

instance : Inhabited (Vox G R) := ⟨⊥⟩

@[simp] lemma run_bot (j : A →+ R) : run (G := G) ⊥ j = ⊥ := rfl
@[simp] lemma run_sup (P Q : Vox G R) (j : A →+ R) :
    (P ⊔ Q).run j = P.run j ⊔ Q.run j := rfl

variable {ι : Type*}

lemma run_finset_sup (s : Finset ι) (p : ι → Vox G R) (j : A →+ R) :
    (s.sup p).run j = s.sup fun i => (p i).run j := by
  classical induction s using Finset.induction_on <;> simp [*]

/-- Restrict coefficients. -/
def pull (f : S →+ R) (P : Vox G R) : Vox G S where
  run j := P.run (f.comp j)
  comp j h := P.comp (f.comp j) h

@[simp] lemma run_pull (P : Vox G R) (f : S →+ R) (j : A →+ S) :
    (P.pull f).run j = P.run (f.comp j) := rfl

lemma pull_mono (f : S →+ R) : Monotone (pull (G := G) f) :=
  fun _ _ h _ _ _ _ => h _

@[simp] lemma pull_bot (f : S →+ R) : pull (G := G) f ⊥ = ⊥ := rfl
@[simp] lemma pull_sup (P Q : Vox G R) (f : S →+ R) :
    (P ⊔ Q).pull f = P.pull f ⊔ Q.pull f := rfl

lemma pull_finset_sup (s : Finset ι) (p : ι → Vox G R) (f : S →+ R) :
    (s.sup p).pull f = s.sup fun i => (p i).pull f := by
  apply ext; intro _ _ _ j; rw [run_pull, run_finset_sup, run_finset_sup]; rfl

@[simp] lemma pull_id (P : Vox G R) : P.pull (.id _) = P := rfl

lemma pull_comp (P : Vox G R) (f : S →+ R) (g : T →+ S) :
    P.pull (f.comp g) = (P.pull f).pull g := rfl

/-- Actual Echo is Vox. -/
def ofEcho (P : Echo G R) : Vox G R where
  run j := P.pull j
  comp _ _ := rfl

@[simp] lemma run_ofEcho (P : Echo G R) (j : A →+ R) :
    (ofEcho P).run j = P.pull j := rfl

open AddMonoidHom

lemma left (P : Vox G R) (i : A →+ R) (j : D →+ R) :
    (P.run (i.coprod j)).pull (inl ..) = P.run i := by
  rw [← P.comp, coprod_comp_inl]

lemma right (P : Vox G R) (i : A →+ R) (j : D →+ R) :
    (P.run (i.coprod j)).pull (inr ..) = P.run j := by
  rw [← P.comp, coprod_comp_inr]

variable [Echo.Caliper G]

@[simp] lemma run_zero (P : Vox G R) : P.run (0 : A →+ R) = ⊥ := by
  simpa using P.comp (0 : A →+ R) (0 : A →+ A)

lemma run_add (P : Vox G R) (i j : A →+ R) :
    P.run (i + j) ≤ P.run i ⊔ P.run j := by
  have e : i + j = (i.coprod j).comp (inl .. + inr A A) := by
    ext x; simp
  rw [e, P.comp, ← left P i j, ← right P i j]
  exact Echo.pull_add ..

lemma run_sub (P : Vox G R) (i j : A →+ R) :
    P.run (i - j) ≤ P.run i ⊔ P.run j := by
  have e : i - j = (i.coprod j).comp (inl .. - inr A A) := by
    ext x; simp
  rw [e, P.comp, ← left P i j, ← right P i j]
  exact Echo.pull_sub ..

@[simp] lemma pull_zero (P : Vox G R) : P.pull (0 : S →+ R) = ⊥ :=
  ext fun _ _ _ _ => run_zero P

lemma pull_add (P : Vox G R) (f g : S →+ R) :
    P.pull (f + g) ≤ P.pull f ⊔ P.pull g := by
  intro _ _ _ j; exact run_add P _ _

lemma pull_sub (P : Vox G R) (f g : S →+ R) :
    P.pull (f - g) ≤ P.pull f ⊔ P.pull g := by
  intro _ _ _ j; exact run_sub P _ _

lemma run_sum (P : Vox G R) (f : ι → A →+ R) (s : Finset ι) :
    P.run (∑ i ∈ s, f i) ≤ s.sup fun i => P.run (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (P.run_add ..).trans (sup_le_sup le_rfl ih)

/-! ## Capture -/

/-- Length along j. -/
abbrev size (P : Vox G R) (j : A →+ R) : ℝ := (P.run j).len

/-- j fully samples P. -/
def Seen (P : Vox G R) (j : A →+ R) : Prop :=
  Every fun i => P.size i ≤ P.size j

lemma size_mono (j : A →+ R) (le : P ≤ Q) : P.size j ≤ Q.size j :=
  Echo.len_mono (le j)

variable {j : A →+ R}

lemma Seen.left (sq : Q.Seen j) (i : D →+ R) :
    (Q.run (j.coprod i)).Full (inl ..) := by
  apply le_antisymm (Echo.len_pull_le ..)
  rw [Vox.left]; exact sq _

lemma Seen.down (sq : Q.Seen j) (le : P ≤ Q) : P.Seen j := by
  intro _ _ _ i
  have h := (sq.left i).mono (le _)
  unfold Echo.Full at h
  dsimp only [size]
  rw [Vox.left] at h
  rw [h, ← right P j i]
  exact Echo.len_pull_le ..

lemma Seen.eq (sq : Q.Seen j) (le : P ≤ Q)
    (h : Q.size j ≤ P.size j) : P = Q := by
  apply ext
  intro _ _ _ i
  have sp := sq.down le
  have hl : P.size j = P.size (j.coprod i) := by
    unfold size; rw [← Vox.left P j i]; exact sp.left i
  have e := Echo.eq_of_le_len (le _) ((sq _).trans (h.trans_eq hl))
  rw [← right P j i, ← right Q j i, e]

lemma Seen.reflect (s : (P ⊔ Q).Seen j) (le : P.run j ≤ Q.run j) :
    P ≤ Q := by
  apply sup_eq_right.mp
  exact (s.eq le_sup_right (by unfold size; rw [run_sup, sup_eq_right.mpr le])).symm

lemma Seen.loss (sq : Q.Seen j) (le : P ≤ Q) (i : D →+ R) :
    P.size j - P.size i ≤ Q.size j - Q.size i := by
  have sp := sq.down le
  have e := Echo.Caliper.loss (inr ..) (le (j.coprod i))
  rwa [right, right, ← sp.left i, ← sq.left i, Vox.left, Vox.left] at e

omit [Echo.Caliper G] in
lemma Seen.of_full (sq : Q.Seen j) {i : D →+ R} (h : Q.size j ≤ Q.size i) :
    Q.Seen i := by intro _ _ _ k; exact (sq k).trans h

lemma seen_id [FG R] (P : Vox G R) : P.Seen (.id _) := by
  intro _ _ _ i
  have e := Echo.len_pull_le (P.run (.id _)) i; rwa [← P.comp] at e

/-- Discard a bottom vertical piece (t≥0). -/
def drop (t : ℝ) (P : Vox G R) : Vox G R where
  run j := (P.run j).drop (max t 0)
  comp i f := by rw [P.comp]; exact Echo.pull_drop _ _ (le_max_right ..)

lemma run_drop (P : Vox G R) (j : A →+ R) {t : ℝ} (ht : 0 ≤ t) :
    (P.drop t).run j = (P.run j).drop t := by
  change (P.run j).drop (max t 0) = _; rw [max_eq_left ht]

lemma pull_drop (P : Vox G R) (f : S →+ R) (t : ℝ) :
    (P.drop t).pull f = (P.pull f).drop t := rfl

end Add

section Mul

variable {R : Type} [CommRing R] {P Q Z : Vox G R}
variable {j : A →+ R} {x y z : R}

open AddMonoidHom

/-- Contravariant multiplication. -/
instance : MulAction R (Vox G R) where
  smul x := pull (mulLeft x)
  one_smul P := by
    have e : mulLeft (1 : R) = .id _ := by ext; exact one_mul _
    exact congrArg (pull · P) e
  mul_smul x y P := by
    have e : mulLeft (x*y) = (mulLeft y).comp (mulLeft x) := by
      ext r; exact (congrArg (· * r) (mul_comm _ _)).trans (mul_assoc ..)
    exact congrArg (pull · P) e

lemma acts (P : Vox G R) (x : R) : x • P = P.pull (mulLeft x) := rfl

lemma run_act (P : Vox G R) (x : R) (j : A →+ R) :
    (x • P).run j = P.run ((mulLeft x).comp j) := rfl

lemma act_mono (x : R) : Monotone (fun P : Vox G R => x • P) := pull_mono _

lemma act_bot (x : R) : x • (⊥ : Vox G R) = ⊥ := rfl

lemma act_sup (P Q : Vox G R) (x : R) :
    x • (P ⊔ Q) = x • P ⊔ x • Q := rfl

lemma act_finset_sup {ι : Type*} (s : Finset ι) (p : ι → Vox G R) (x : R) :
    x • s.sup p = s.sup fun i => x • p i :=
  pull_finset_sup ..

lemma act_comm (x y : R) (P : Vox G R) : x • y • P = y • x • P := by
  rw [← mul_smul, ← mul_smul, mul_comm]

/-- Module-like sensor. -/
def Stable (P : Vox G R) : Prop := ∀ x : R, x • P ≤ P

lemma Stable.act (h : P.Stable) (x : R) : (x • P).Stable := by
  intro y
  rw [act_comm]
  exact act_mono x (h y)

lemma Stable.of_dvd (h : P.Stable) (dvd : y ∣ x) : x • P ≤ y • P := by
  obtain ⟨z,rfl⟩ := dvd
  rw [mul_smul]
  exact act_mono _ (h _)

lemma Stable.sup (h : P.Stable) (k : Q.Stable) : (P ⊔ Q).Stable :=
  fun x => sup_le_sup (h x) (k x)

lemma Seen.size_act (s : P.Seen j) (x : R) : (x • P).size j ≤ P.size j :=
  s ((mulLeft x).comp j)

variable [Echo.Caliper G]

lemma Seen.loss_act (s : P.Seen j) (le : Q ≤ P) (x : R) :
    Q.size j - (x • Q).size j ≤ P.size j - (x • P).size j :=
  s.loss le ((mulLeft x).comp j)

lemma act_drop (P : Vox G R) (x : R) (t : ℝ) :
    x • P.drop t = (x • P).drop t := rfl

lemma act_zero (P : Vox G R) : (0:R) • P = ⊥ := by
  have e : mulLeft (0:R) = 0 := by ext; exact zero_mul _
  rw [acts, e, pull_zero]

lemma act_add (P : Vox G R) (x y : R) : (x+y) • P ≤ x • P ⊔ y • P := by
  have e : mulLeft (x+y) = mulLeft x + mulLeft y := by ext; exact add_mul ..
  rw [acts, e]; exact pull_add ..

lemma act_sub (P : Vox G R) (x y : R) : (x-y) • P ≤ x • P ⊔ y • P := by
  have e : mulLeft (x-y) = mulLeft x - mulLeft y := by ext; exact sub_mul ..
  rw [acts, e]; exact pull_sub ..

lemma act_eq (h : (x-y) • P = ⊥) : x • P = y • P := by
  have a := act_add P (x-y) y
  have b := act_sub P x (x-y)
  rw [h, bot_sup_eq, sub_add_cancel] at a
  rw [h, sup_bot_eq, sub_sub_cancel] at b
  exact le_antisymm a b

/-- Scalars mapping P into Q. -/
def Stable.conductor (h : P.Stable) (Q : Vox G R) : Ideal R where
  carrier := {x | x • P ≤ Q}
  zero_mem' := (act_zero P).trans_le bot_le
  add_mem' a b := (act_add P ..).trans (sup_le a b)
  smul_mem' r x a := (h.of_dvd (dvd_mul_left x r)).trans a

lemma Stable.span (h : P.Stable) {s : Set R} (hs : ∀ x ∈ s, x • P ≤ Q)
    (hx : x ∈ Ideal.span s) : x • P ≤ Q :=
  Ideal.span_le.mpr (show s ⊆ h.conductor Q from fun _ => hs _) hx

/-- Annihilator. -/
def ann (P : Vox G R) : Ideal R where
  carrier := {x | x • P = ⊥}
  zero_mem' := act_zero P
  add_mem' a b := bot_unique ((act_add P ..).trans (sup_le (le_of_eq a) (le_of_eq b)))
  smul_mem' r x a := by
    show (r*x) • P = ⊥
    rw [mul_smul, show x • P = ⊥ from a, act_bot]

lemma mem_ann : x ∈ P.ann ↔ x • P = ⊥ := .rfl

lemma ann_anti (le : P ≤ Q) : Q.ann ≤ P.ann :=
  fun _ h => mem_ann.mpr (bot_unique ((act_mono _ le).trans_eq (mem_ann.mp h)))

end Mul
end Vox
end OAI.NumberTheory.Langlands.WeightMonodromy
