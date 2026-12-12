module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Stability

/-!
# Entropy of errors in digit operations

Bounds on the Shannon entropy of differences control carries and the
error in approximating a Cayley basis change by a permutation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed

open StateSpace Circuit Return CAT DigitPhase
open scoped MatrixGroups

variable {X Y Z : Type} [Alphabet X]

section groups
variable [AddCommGroup Y] [AddCommGroup Z]

def Drift (f g : X → Y) (b : ℝ) : Prop :=
  shannon (fun x => f x - g x) ≤ b

namespace Drift
variable {f g : X → Y} {a b : ℝ}

lemma mono (h : Drift f g a) (hab : a ≤ b) : Drift f g b :=
  le_trans h hab

lemma nonneg (h : Drift f g a) : 0 ≤ a := (shannon_nonneg _).trans h

lemma refl (f : X → Y) : Drift f f 0 := by simp [Drift]

lemma via {p q : X → Z} (h : Drift f g a)
    (he : Refines (fun x => f x - g x) (fun x => p x - q x)) :
    Drift p q a := (shannon_mono he).trans h

lemma via_eq {p q : X → Y} (h : Drift f g a)
    (he : ∀ x, p x - q x = f x - g x) : Drift p q a :=
  h.via (by simp only [he]; exact .refl _)

lemma symm (h : Drift f g a) : Drift g f a :=
  h.via (fun _ _ e => by simpa using congrArg Neg.neg e)

lemma prod {p q : X → Z} (h : Drift f g a) (j : Drift p q b) :
    Drift (fun x => (f x, p x)) (fun x => (g x, q x)) (a + b) :=
  (shannon_pair_le _ _).trans (add_le_add h j)

lemma map (h : Drift f g a) (m : Y →+ Z) :
    Drift (fun x => m (f x)) (fun x => m (g x)) a :=
  h.via (fun _ _ e => by simpa using congrArg m e)

lemma add {p q : X → Y} (h : Drift f g a) (j : Drift p q b) :
    Drift (fun x => f x + p x) (fun x => g x + q x) (a + b) := by
  have hh := (h.prod j).map (AddMonoidHom.fst Y Y + AddMonoidHom.snd Y Y)
  simpa using hh

lemma trans {p : X → Y} (h : Drift f g a) (j : Drift g p b) :
    Drift f p (a + b) := (h.add j).via_eq (fun x => by abel)

lemma fst {p q : X → Y × Z} (h : Drift p q a) :
    Drift (fun x => (p x).1) (fun x => (q x).1) a :=
  h.map (AddMonoidHom.fst _ _)

lemma snd {p q : X → Y × Z} (h : Drift p q a) :
    Drift (fun x => (p x).2) (fun x => (q x).2) a :=
  h.map (AddMonoidHom.snd _ _)

/-- If a homomorphism rounds to an injection with a small correction,
one can detect low entropy errors after applying it. -/
lemma reflect (m : Y →+ Z) (σ : Y → Z) (inj : Function.Injective σ)
    (h : Drift (fun x => m (f x)) (fun x => m (g x)) a)
    (err : Drift (fun x => σ (f x - g x)) (fun x => m (f x - g x)) b) :
    Drift f g (b + a) := by
  have d : Drift (fun x => m (f x - g x)) (fun _ => 0) a :=
    h.via_eq (by simp)
  exact (err.trans d).via (fun _ _ e => inj (by simpa using e))

end Drift

/-- One-bit error. -/
lemma drift_bit {f g : X → Y} (u v : Y)
    (h : ∀ x, f x - g x = u ∨ f x - g x = v) :
    Drift f g 1 := by
  classical
  let b (x : X) := decide (f x - g x = u)
  have r : Refines b (fun x => f x - g x) := by
    intro x y e
    simp only [b, decide_eq_decide] at e
    dsimp only
    by_cases hx : f x - g x = u
    · rw [hx, e.mp hx]
    · rw [(h x).resolve_left hx, (h y).resolve_left (mt e.mpr hx)]
  refine (shannon_mono r).trans ((shannon_le_target b).trans ?_)
  simpa [width] using (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (show 2 - 1 ≤ (1:ℝ) by norm_num)

/-- Approximately additive on statistics, at cost one. -/
structure Digital (d : Y → Z) : Prop where
  zero : d 0 = 0
  add {X : Type} [Alphabet X] (f g : X → Y) :
    Drift (fun x => d (f x + g x)) (fun x => d (f x) + d (g x)) 1

namespace Digital

variable {d : Y → Z} (hd : Digital d)
include hd

lemma sub (f g : X → Y) :
    Drift (fun x => d (f x - g x)) (fun x => d (f x) - d (g x)) 1 :=
  (hd.add (fun x => f x - g x) g).symm.via_eq fun x => by rw [sub_add_cancel]; abel

lemma carry {f g : X → Y} {a} (h : Drift f g a) :
    Drift (fun x => d (f x)) (fun x => d (g x)) (1 + a) := by
  have e : Drift (fun x => d (f x - g x)) (fun _ => 0) a := by
    exact h.via (fun _ _ r => by simpa using congrArg d r)
  exact ((hd.sub f g).symm.trans e).via_eq (by simp)

lemma zsmul (j : ℤ) (f : X → Y) :
    Drift (fun x => d (j • f x)) (fun x => j • d (f x)) |(j:ℝ)| := by
  induction j using Int.induction_on with
  | zero => simp [hd.zero]; exact .refl _
  | succ n ih =>
    have p := hd.add (fun x => (n:ℤ) • f x) f
    have q : Drift (fun x => d ((n:ℤ) • f x) + d (f x))
        (fun x => ((n:ℤ) + 1) • d (f x)) |(((n:ℤ)):ℝ)| :=
      ih.via_eq (fun x => by rw [add_smul, one_smul]; abel)
    simp only [add_smul, one_smul] at q ⊢
    exact (p.trans q).mono (by push_cast; rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith)
  | pred n ih =>
    have p := hd.sub (fun x => -(n:ℤ) • f x) f
    have q : Drift (fun x => d (-(n:ℤ) • f x) - d (f x))
        (fun x => -(n:ℤ) • d (f x) - d (f x)) |((-(n:ℤ):ℤ) : ℝ)| :=
      ih.via_eq (fun _ => sub_sub_sub_cancel_right ..)
    simp only [sub_smul, one_smul]
    exact (p.trans q).mono (by push_cast; rw [abs_neg, abs_of_nonneg (by positivity),
      abs_of_nonpos (by linarith)]; linarith)

end Digital
end groups

/-! ### Butterfly basis change -/

abbrev Four (X : Type) := (X × X) × (X × X)

def twofold (d : Y → Z) (v : Y × Y) : Z × Z := (d v.1, d v.2)

def fourfold (d : Y → Z) : Four Y → Four Z := twofold (twofold d)

section

variable [AddCommGroup Y] [AddCommGroup Z]

/-- Basis matrix, explicitly as a label map on a dimer after shuffling
the inputs. On complex coordinates made by treating the first input
line as real parts and the second as imaginary parts, this sends
(z,w) to (z−iw,z+iw). -/
def butterfly (Y : Type) [AddCommGroup Y] : Four Y →+ Four Y where
  toFun | ((a,b),(c,d)) => ((a + d, c - b), (a - d, c + b))
  map_zero' := Prod.ext (Prod.ext (add_zero _) (sub_zero _))
    (Prod.ext (sub_zero _) (add_zero _))
  map_add' u v := by
    rcases u with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    rcases v with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    simp
    constructor <;> constructor <;> abel

lemma butterfly_apply (v : Four Y) :
    butterfly Y v = ((v.1.1 + v.2.2, v.2.1 - v.1.2),
      (v.1.1 - v.2.2, v.2.1 + v.1.2)) := rfl

namespace Digital

variable {d : Y → Z} (hd : Digital d)
include hd

lemma twofold {f g : X → Y × Y} {a} (h : Drift f g a) :
    Drift (fun x => twofold d (f x)) (fun x => twofold d (g x)) (2 * (1 + a)) := by
  rw [two_mul]
  exact (hd.carry h.fst).prod (hd.carry h.snd)

lemma fourfold {f g : X → Four Y} {a} (h : Drift f g a) :
    Drift (fun x => fourfold d (f x)) (fun x => fourfold d (g x)) (4 * (1 + a)) := by
  rw [show 4 * (1 + a) = 2 * (1 + a) + 2 * (1 + a) by ring]
  exact (hd.twofold h.fst).prod (hd.twofold h.snd)

lemma butterfly (f : X → Four Y) :
    Drift (fun x => Seed.fourfold d (butterfly _ (f x)))
      (fun x => butterfly _ (Seed.fourfold d (f x))) 4 := by
  let a (x) := (f x).1.1
  let b (x) := (f x).1.2
  let c (x) := (f x).2.1
  let e (x) := (f x).2.2
  rw [show (4 : ℝ) = (1 + 1) + (1 + 1) by norm_num]
  exact ((hd.add a e).prod (hd.sub c b)).prod ((hd.sub a e).prod (hd.add c b))

end Digital

end

private def rotate : (n : ℕ) → Equiv.Perm (Bits n)
  | 0 => 1
  | m+1 =>
    (Bits.chart m 1 rfl).trans
      ((Equiv.prodComm ..).trans (Bits.chart 1 m (Nat.add_comm ..)).symm)

private lemma rotate_cost {n} (f : X → Bits n) :
    Drift (fun x => rotate n (f x)) (fun x => f x + f x) 1 := by
  cases n with
  | zero =>
    let : Subsingleton (Bits 0) := inferInstanceAs (Subsingleton (ZMod 1))
    exact drift_bit 0 0 (fun _ => .inl (Subsingleton.elim _ _))
  | succ m =>
    let e := Bits.chart m 1 (n := m+1) rfl
    have h₀ : (2 : Bits (m+1))^(m+1) = 0 := by exact_mod_cast ZMod.natCast_self (2^(m+1))
    have eq (x : Bits (m+1)) :
        rotate (m+1) x - (x + x) = ((e x).2.val : Bits (m+1)) := by
      obtain ⟨⟨a,b⟩, rfl⟩ := e.symm.surjective x
      rw [rotate, Equiv.trans_apply, Equiv.trans_apply,
        show Bits.chart m 1 (n := m+1) rfl = e from rfl, Equiv.apply_symm_apply]
      let r : Bits (m+1) := ↑(a.val + 2^m*b.val : ℕ)
      change (↑(b.val + 2^1 * a.val : ℕ) : Bits (m+1)) - (r + r) = (b.val : Bits (m+1))
      dsimp only [r]
      push_cast
      linear_combination -(b.val : Bits (m+1)) * h₀
    apply drift_bit 0 1
    intro x
    rw [eq]
    have h := ZMod.val_lt (e (f x)).2
    interval_cases ((e (f x)).2.val) <;> simp

private def tilt (n : ℕ) : LinePair n → LinePair n
  | ((a,b),(c,d)) => ((a + d, rotate n c - (c + b)), (rotate n a - (a + d), c + b))

private lemma injective_tilt (n : ℕ) : Function.Injective (tilt n) := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨a',b'⟩,⟨c',d'⟩⟩ e
  simp only [tilt, Prod.mk.injEq] at e
  rcases e with ⟨⟨hp,hq⟩,⟨hr,hs⟩⟩
  rw [hp, sub_left_inj] at hr
  rw [hs, sub_left_inj] at hq
  obtain rfl := (rotate n).injective hr
  obtain rfl := (rotate n).injective hq
  obtain rfl := add_left_cancel hp
  obtain rfl := add_left_cancel hs
  rfl

private lemma tilt_cost {n} (f : X → LinePair n) :
    Drift (fun x => tilt n (f x)) (fun x => butterfly _ (f x)) 2 := by
  have m (a b : X → Bits n) :
      Drift (fun x => rotate n (a x) - (a x + b x)) (fun x => a x - b x) 1 :=
    (rotate_cost a).via_eq (fun _ => by abel)
  let a (x) := (f x).1.1
  let b (x) := (f x).1.2
  let c (x) := (f x).2.1
  let d (x) := (f x).2.2
  rw [show (2 : ℝ) = (0 + 1) + (1 + 0) by norm_num]
  exact ((Drift.refl _).prod (m c b)).prod ((m a d).prod (Drift.refl _))

theorem exists_basis_perm (n : ℕ) :
    ∃ σ : Equiv.Perm (LinePair n), ∀ {Y} [Alphabet Y] (f : Y → LinePair n),
      Drift (fun x => σ (f x)) (fun x => butterfly _ (f x)) 2 := by
  let e := Equiv.ofBijective (tilt n) ((Finite.injective_iff_bijective).mp (injective_tilt n))
  exact ⟨e, fun f => tilt_cost f⟩

def basisPerm (n : ℕ) := (exists_basis_perm n).choose

theorem basis_perm_cost {n} (f : X → LinePair n) :
    Drift (fun x => basisPerm n (f x)) (fun x => butterfly _ (f x)) 2 :=
  (exists_basis_perm n).choose_spec _

theorem Digital.basis_perm {n} [AddCommGroup Y] {d : Bits n → Y}
    (hd : Digital d) (f : X → LinePair n) :
    Drift (fun x => Seed.fourfold d (basisPerm n (f x)))
      (fun x => Seed.butterfly _ (Seed.fourfold d (f x))) 16 :=
  ((hd.fourfold (basis_perm_cost f)).trans (hd.butterfly f)).mono (by norm_num)

/-! ### Comparing butterfly with the action on both sides -/

def couple (n : ℕ) (g : Deck) : Equiv.Perm (LinePair n) :=
  Equiv.prodCongr (motion n g) (motion n g)

/-- Label rotation on the dimer. -/
def wing (n : ℕ) (g : Deck) : Equiv.Perm (LinePair n) :=
  (pairEquiv n).trans ((spin n Unit (cayley g)).trans (pairEquiv n).symm)

lemma pairEquiv_wing {n} (g : Deck) (x : LinePair n) :
    pairEquiv n (wing n g x) = spin n Unit (cayley g) (pairEquiv n x) := by
  simp [wing]

private def nest {n} : ComplexDigits n (Fin 2) ≃+ LinePair n :=
  (LinearEquiv.finTwoArrow ℤ (Line n)).toAddEquiv

variable {n : ℕ}

private lemma wing_act (g : Deck) (v : ComplexDigits n (Fin 2)) :
    wing n g (nest v) = nest (ComplexDigits.actG (cayley g).val v) := by
  apply (pairEquiv n).injective
  rw [pairEquiv_wing]
  funext u
  cases u with
  | inl =>
    rw [spin_inl]
    change Line.actG _ (v 0) + Line.actG _ (v 1) = ComplexDigits.actG (cayley g).val v 0
    rw [ComplexDigits.actG_apply, Fin.sum_univ_two]
  | inr =>
    rw [spin_inr]
    change Line.actG _ (v 0) + Line.actG _ (v 1) = ComplexDigits.actG (cayley g).val v 1
    rw [ComplexDigits.actG_apply, Fin.sum_univ_two]

lemma wing_add (g : Deck) (x y : LinePair n) :
    wing n g (x + y) = wing n g x + wing n g y := by
  obtain ⟨u, rfl⟩ := nest.surjective x
  obtain ⟨v, rfl⟩ := nest.surjective y
  rw [← map_add, wing_act, wing_act, wing_act, map_add, map_add]

private def align (x : LinePair n) : ComplexDigits n (Fin 2) :=
  fun i => (axis n x.1 i, axis n x.2 i)

private lemma couple_align (g : Deck) (x : LinePair n) :
    align (couple n g x) = ComplexDigits.actG (contra g) (align x) := by
  funext i
  change (axis n (motion n g x.1) i, axis n (motion n g x.2) i) = _
  rw [axis_motion, axis_motion, ComplexDigits.actG_apply]
  ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Line.actG_apply, align]

private lemma butterfly_act (x : LinePair n) :
    butterfly _ x = nest (ComplexDigits.actG basis (align x)) := by
  rw [butterfly_apply]
  change _ = (ComplexDigits.actG basis (align x) 0, ComplexDigits.actG basis (align x) 1)
  ext <;> simp [ComplexDigits.actG_apply, basis, align, Fin.sum_univ_two, gI, Line.actG_apply] <;> abel

lemma butterfly_couple (g : Deck) (x : LinePair n) :
    butterfly _ (couple n g x) = wing n g (butterfly _ x) := by
  rw [butterfly_act, butterfly_act x, wing_act, couple_align,
    ← ComplexDigits.actG_mul, ← ComplexDigits.actG_mul, cayley_mul]

/-- Error permutation in the butterfly square when the basis
is rounded to a permutation. -/
def jitter (n : ℕ) (g : Deck) : Equiv.Perm (LinePair n) :=
  (((basisPerm n).trans (wing n g)).trans (basisPerm n).symm).trans (couple n g).symm

lemma jitter_eq (g : Deck) (x : LinePair n) :
    basisPerm n (couple n g (jitter n g x)) = wing n g (basisPerm n x) := by
  simp [jitter]

private def wingPlus (n : ℕ) (g : Deck) : LinePair n ≃+ LinePair n where
  toEquiv := wing n g
  map_add' := wing_add g

lemma jitter_drift (g : Deck) :
    Drift (fun x => jitter n g x) (fun x => x) 6 := by
  have h := basis_perm_cost (fun x => couple n g (jitter n g x))
  simp only [jitter_eq, butterfly_couple] at h
  change Drift (fun x => wingPlus n g (basisPerm n x))
    (fun x => wingPlus n g (butterfly _ (jitter n g x))) 2 at h
  have h' : Drift (fun x => basisPerm n x) (fun x => butterfly _ (jitter n g x)) 2 := by
    simpa using h.map (wingPlus n g).symm.toAddMonoidHom
  rw [show (6 : ℝ) = 2 + (2 + 2) by norm_num]
  exact Drift.reflect (butterfly _) _ (basisPerm n).injective
    (h'.symm.trans (basis_perm_cost (fun x => x))) (basis_perm_cost _)

/-! ### Reading errors -/

def motionCost (γ : SL(2, ℤ)) : ℝ :=
  let r i := 1 + (|(γ⁻¹ 0 i : ℝ)| + |(γ⁻¹ 1 i : ℝ)|)
  r 1 + r 0

lemma motion_coords (γ : SL(2, ℤ)) (x : Line n) :
    motion n γ x =
    (γ⁻¹ 0 1 • x.2 + γ⁻¹ 1 1 • x.1, γ⁻¹ 0 0 • x.2 + γ⁻¹ 1 0 • x.1) := by
  apply (axis n).injective
  rw [axis_motion]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma Digital.motion_drift {p} {d : Bits n → Bits p}
    (hd : Digital d) (γ : SL(2, ℤ)) :
    Drift (fun x => Seed.twofold d (motion n γ x)) (fun x => motion p γ (Seed.twofold d x))
      (motionCost γ) := by
  have h (a b : ℤ) : Drift (fun x : Line n => d (a • x.2 + b • x.1))
      (fun x => a • d x.2 + b • d x.1) (1 + (|(a:ℝ)| + |(b:ℝ)|)) :=
    (hd.add (fun x : Line n => a • x.2) (fun x : Line n => b • x.1)).trans
      ((hd.zsmul a (fun x : Line n => x.2)).add (hd.zsmul b (fun x : Line n => x.1)))
  simp only [motion_coords]
  exact (h (γ⁻¹ 0 1) (γ⁻¹ 1 1)).prod (h (γ⁻¹ 0 0) (γ⁻¹ 1 0))
