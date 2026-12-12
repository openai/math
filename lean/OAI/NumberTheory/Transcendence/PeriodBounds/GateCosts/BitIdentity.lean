module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.BitCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.ControlledOperation
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PairingEstimate
import all OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Entrywise
import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Continuity

-- Direct reuse of Grain helpers (including private, not exporting their names).


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel ComplexGL Shear

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Any coefficient in the disk of radius two as a sum of two phases. -/
lemma split_phase (z : ℂ) (hz : ‖z‖ ≤ 2) :
    ∃ a b, z = rot a + rot b := by
  obtain ⟨a,b,e⟩ := MatrixAction.Construction.sum_circles z
  have k (c : Circle) : rot (c:ℂ).arg = c := by
    simpa [rot] using Complex.norm_mul_exp_arg_mul_I (c:ℂ)
  exact ⟨(a:ℂ).arg,(b:ℂ).arg,by rw [k,k]; exact e hz⟩

lemma tick_det (i : Bit) (t : ℝ) : tick i t 0 * tick i t 1 = 1 := by
  exact MatrixAction.Entrywise.tick_det i t

lemma tick_unit (i : Bit) (t : ℝ) (j : Bit) :
    ‖(tick i t j : ℂ)‖ = 1 :=
  MatrixAction.Entrywise.tick_unit i t j

lemma tick_ratio {i j : Bit} (h : i ≠ j) (t : ℝ) :
    (tick i t i : ℂ) / tick i t j = rot t := by
  exact MatrixAction.Entrywise.tick_ratio h t

section block

variable {R : Type} [Fintype R] [DecidableEq R]

omit [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] in
lemma front {p q : Q} (h : p ≠ q) (i j : R) :
    (p,i) ≠ (q,j) := MatrixAction.Entrywise.front h i j

omit [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] in
lemma back {i j : R} (h : i ≠ j) (p : Q) :
    (p,i) ≠ (p,j) := MatrixAction.Entrywise.back h p

lemma isolate {i j : R} (h : i ≠ j) (p : Q) (w : ℂ) :
    block (fun q => additive h (if q = p then w else 0)) =
      additive (back h p) w := by
  exact MatrixAction.Entrywise.isolate h p w

lemma dup {i j : R} (h : i ≠ j) (w : ℂ) :
    (1 : ComplexGL Bit).kronecker (additive h w) =
      additive (back h (0:Bit)) w * additive (back h (1:Bit)) w := by
  exact MatrixAction.Entrywise.dup h w

lemma dup' {p q : Q} (h : p ≠ q) (w : ℂ) :
    (additive h w).kronecker (1 : ComplexGL Bit) =
      additive (front h (0:Bit) 0) w * additive (front h (1:Bit) 1) w := by
  exact MatrixAction.Entrywise.dup' h w

end block

lemma tick_su (i : Bit) (t : ℝ) :
    Uni (diag (tick i t)) ∧ (diag (tick i t)).val.det = 1 :=
  ⟨.diag (tick_unit i t), by simp [Fin.prod_univ_two, ← Units.val_mul, tick_det]⟩

lemma tick_inv (t : ℝ) : tick 1 t = (tick 0 t)⁻¹ := by
  ext i
  fin_cases i <;> simp [tick,rot, ← Complex.exp_neg]

variable {Λ : Type}

lemma splits {f : Λ → ℂ} {d : ℝ} (hd : 0 < d) (h : ∀ x, ‖f x‖ ≤ d) :
    ∃ a b, Split d a b f := by
  have k x : ‖f x / d‖ ≤ 2 := by
    rw [norm_div, Complex.norm_of_nonneg hd.le, div_le_iff₀ hd]
    linarith [h x]
  choose a b he using fun x => split_phase _ (k x)
  exact ⟨a,b,fun x => by rw [← he x, div_mul_cancel₀ _ (show (d : ℂ) ≠ 0 by exact_mod_cast hd.ne')]⟩

abbrev Thread := {s : Stitch // s.p.i ≠ s.p.j ∧ s.q.i ≠ s.q.j}

-- From StitchProof, exposing also which strokes are used.
lemma knitting {η : ℝ} {c d : Λ → ℝ} {f : Λ → ℂ} (s : Split (η*η) c d f)
    {i j} (h : i ≠ j) :
    ∃ r t u v : Thread, ∀ x,
      let g (e : Thread) := stitch e.1 η (c x) (d x)
      aim (additive h (f x)) = (g r * g t) * (g u * g v) := by
  have half {p q : Quart} (g : p ≠ q) (b : Bit) :
      ∃ t : Thread, ∀ x, stitch t.1 η (c x) (d x) = additive (front g b b) (f x) := by
    obtain ⟨u,hs,ht⟩ := (show ∀ p q : Quart, ∃ u, p ≠ u ∧ u ≠ q by decide) p q
    obtain ⟨v,hv⟩ := exists_ne b
    refine ⟨⟨⟨⟨_,_,b,v,hs⟩,⟨_,_,v,b,ht⟩,b⟩,hv.symm,hv⟩,fun x => ?_⟩
    have eq z : backTick b z * additive (front hs b v) (η : ℂ) * (backTick b z)⁻¹ =
        additive (front hs b v) (rot z * η) := by
      rw [backTick, ← diag.map_one, diag_kron, diag_additive]
      simp only [Pi.one_apply,one_mul,tick_ratio hv.symm]
    dsimp only [stitch]
    rw [eq,eq,← additive_add, ← MatrixAction.Entrywise.via (front g b b),
      ← add_mul, mul_assoc, ← Complex.ofReal_mul, ← s]
  choose t eq using fun k b => half (front h k k) b
  refine ⟨t 0 0,t 0 1,t 1 0,t 1 1,fun x => ?_⟩
  simp only [eq]
  rw [aim,dup', ← one_mul (1 : ComplexGL Bit), kron_mul, dup', dup']

lemma backTick_inv (z) : backTick 1 z = (backTick 0 z)⁻¹ := by
  rw [backTick, backTick, tick_inv, map_inv, ← kron_inv, inv_one]

structure Mint (G : Type*) [Group G] where
  pay : G → ℝ → Prop
  one : pay 1 0
  weaken {g p q} : pay g p → p ≤ q → pay g q
  mul {g h p q} : pay g p → pay h q → pay (g*h) (p+q)
  inv {g p} : pay g p → pay g⁻¹ p

namespace Mint
variable {G H : Type*} [Group G] [Group H]

def via (C : Mint G) (f : H →* G) : Mint H where
  pay g := C.pay (f g)
  one := by rw [map_one]; exact C.one
  weaken := C.weaken
  mul a b := by rw [map_mul]; exact C.mul a b
  inv a := by rw [map_inv]; exact C.inv a

variable (C : Mint G) {g h : G} {p q : ℝ}

lemma of_eq (a : C.pay g p) (e : h = g) (r : p ≤ q) : C.pay h q :=
  e.symm ▸ C.weaken a r

lemma conj (a : C.pay g p) (b : C.pay h q) : C.pay (g * h * g⁻¹) (q+2*p) :=
  C.weaken (C.mul (C.mul a b) (C.inv a)) (by apply le_of_eq; ring)

lemma conj0 (a : C.pay g 0) (b : C.pay h q) : C.pay (g * h * g⁻¹) q := by
  simpa using C.conj a b

lemma comm (a : C.pay g p) (b : C.pay h q) :
    C.pay (g * h * g⁻¹ * h⁻¹) (2*p+2*q) :=
  C.weaken (C.mul (C.conj a b) (C.inv b)) (by apply le_of_eq; ring)

lemma pow (a : C.pay g p) (n : ℕ) : C.pay (g^n) (n*p) := by
  induction n with
  | zero => simpa using C.one
  | succ n ih => simpa [pow_succ, add_mul] using C.mul ih a

section
variable (V : Mint (Λ → ComplexGL Bit))

lemma use_tick {a : Λ → ℝ} (h : V.pay (fun x => diag (tick 0 (a x))) p) (i : Bit) :
    V.pay (fun x => diag (tick i (a x))) p := by
  fin_cases i
  · exact h
  · change V.pay (fun x => diag (tick 1 (a x))) p
    simp_rw [tick_inv,map_inv]
    exact V.inv h

lemma direct {d : ℝ} {a b : Λ → ℝ} {f : Λ → ℂ} (s : Split d a b f)
    (ha : V.pay (fun x => diag (tick 0 (a x))) p)
    (hb : V.pay (fun x => diag (tick 0 (b x))) p)
    {i j} (h : i ≠ j) (hr : V.pay (fun _ => additive h (d : ℂ)) q) :
    V.pay (fun x => additive h (f x)) (2*q+4*p) := by
  refine V.of_eq (V.mul (V.conj (V.use_tick ha i) hr) (V.conj (V.use_tick hb i) hr)) ?_
    (by apply le_of_eq; ring)
  funext x
  simp only [Pi.mul_apply, Pi.inv_apply, diag_additive, tick_ratio h, s x, add_mul, additive_add]

end

section
variable (V : Mint (Λ → ComplexGL PairIndex))

lemma use_backTick {a : Λ → ℝ} (h : V.pay (fun x => backTick 0 (a x)) p) (i : Bit) :
    V.pay (fun x => backTick i (a x)) p := by
  fin_cases i
  · exact h
  · change V.pay (fun x => backTick 1 (a x)) p
    refine V.of_eq (V.inv h) ?_ le_rfl
    funext x
    exact backTick_inv _

lemma joint_ne {a b : Λ → ℝ} {η : ℝ} {f : Λ → ℂ} (hspl : Split (η*η) a b f)
    (ha : V.pay (fun x => backTick 0 (a x)) p)
    (hb : V.pay (fun x => backTick 0 (b x)) p)
    (hv : ∀ r : OffDiagonal, r.i ≠ r.j → V.pay (fun _ => additive r.ne (η : ℂ)) q)
    {i j} (h : i ≠ j) :
    V.pay (fun x => aim (additive h (f x))) (24*q+32*p) := by
  obtain ⟨r,t,u,v,g⟩ := knitting hspl h
  have hh (t : Thread) :
      V.pay (fun x => stitch t.1 η (a x) (b x)) (6*q+8*p) := by
    have one := hv t.1.p t.2.1
    exact V.weaken (V.comm
      (V.mul (V.conj (V.use_backTick ha t.1.b) one)
        (V.conj (V.use_backTick hb t.1.b) one))
      (hv t.1.q t.2.2)) (by apply le_of_eq; ring)
  exact V.of_eq (V.mul (V.mul (hh r) (hh t)) (V.mul (hh u) (hh v))) (funext g)
    (by apply le_of_eq; ring)

lemma joint {a b : Λ → ℝ} {η : ℝ} {f : Λ → ℂ} (hspl : Split (η*η) a b f)
    (ha : V.pay (fun x => backTick 0 (a x)) p)
    (hb : V.pay (fun x => backTick 0 (b x)) p)
    (hv : ∀ r : OffDiagonal, V.pay (fun _ => additive r.ne (η : ℂ)) q)
    {i j} (h : i ≠ j) :
    V.pay (fun x => aim (additive h (f x))) (24*q+32*p) :=
  V.joint_ne hspl ha hb (fun r _ => hv r) h

end

end Mint

def tally {G : Type*} [Group G] (S : Set G) : Mint G where
  pay := Reached S
  one := .one
  weaken := .weaken
  mul := .mul
  inv := .inv

lemma reached_aim {a b : Λ → ℝ} {η : ℝ} {f : Λ → ℂ} (hspl : Split (η*η) a b f)
    {i j} (h : i ≠ j) :
    Reached (supplies η a b) (fun x => aim (additive h (f x))) 56 := by
  rw [show (56:ℝ) = 24*1+32*1 by norm_num]
  exact (tally _).joint hspl
    (Reached.mem (Or.inl rfl)) (Reached.mem (Or.inr (Or.inl rfl)))
    (fun r => Reached.mem (Or.inr (Or.inr ⟨r,rfl⟩))) h

section pairing

lemma signs_uni (i j : Q) : Uni (diag (signs i j)) :=
  .diag (by intro x; unfold signs; split <;> simp)

lemma combine_blocks {g : Q → ComplexGL Bit} (d : Q × Bit → ℂˣ) :
    diag d * block g * (diag d)⁻¹ =
      block (fun q => diag (fun i => d (q,i)) * g q * (diag (fun i => d (q,i)))⁻¹) := by
  have e : diag d = block (fun q => diag (fun i => d (q,i))) :=
    (block_diag (fun q i => d (q,i))).symm
  rw [e,← map_inv,← map_mul,← map_mul]
  rfl

private lemma together_sign (i j : Q) (w : ℂ) : diag (signs i j) * together Q w * (diag (signs i j))⁻¹ =
    block (fun q => firstPair (if q = i ∨ q = j then w else -w)) := by
  rw [together,← block_const, combine_blocks]
  apply congrArg block
  funext q
  rw [firstPair,diag_additive]
  split
  · next k => rcases k with rfl|rfl <;> simp [signs]
  · next k =>
      obtain ⟨a,b⟩ := not_or.mp k
      simp [signs,a,b]

-- Allow any pairing as in TransmissionProof.
private lemma coupled {i j : Q} (h : i ≠ j) : Coupling Q i j h := by
  have z : (0 : Bit) ≠ 1 := by decide
  have sign := together_sign i j
  refine ⟨signs_uni .., ?_, sign, ?_⟩
  · exact ⟨Equiv.swap_apply_of_ne_of_ne (back z i) (front h 0 0),
      Equiv.swap_apply_left .., Equiv.swap_apply_right ..,
      Equiv.swap_apply_of_ne_of_ne (front h.symm 1 1) (back z.symm j)⟩
  intro e he w
  obtain ⟨a,b,c,d⟩ := he
  dsimp only
  rw [sign,perm_conj,together,← block_const,← map_mul]
  apply Eq.trans (b := wire e (additive (back z i) w * additive (back z j) w))
  · apply congrArg (wire e)
    rw [← isolate z, ← isolate z, ← map_mul]
    apply congrArg block
    funext q
    simp only [Pi.mul_apply,firstPair,← additive_add]
    congr 1
    by_cases r : q = i
    · simp [r,h]
    by_cases s : q = j
    · simp [s,h.symm]
    simp [r,s]
  · rw [dup',map_mul,wire_additive,wire_additive]
    simp only [a,b,c,d]

end pairing

section cost

variable (V : Mint (Λ → ComplexGL (Q × Bit)))
  (free : ∀ g : ComplexGL (Q × Bit), Uni g → V.pay (fun _ => g) 0)
include free

lemma Mint.paired {f : Λ → ℂ} {p : ℝ} (hp : V.pay (fun x => together Q (f x / 2)) p)
    {i j : Q} (h : i ≠ j) :
    V.pay (fun x => (additive h (f x)).kronecker 1) (2*p) := by
  let c := coupled h
  have a := V.mul (V.conj0 (free _ c.signs_unitary) hp) hp
  have b := V.conj0 (free _ (.perm (pairer i j))) a
  exact V.of_eq b (funext fun x => (c.pair _ c.fit (f x)).symm) (by rw [two_mul])

omit free in
lemma Mint.block_wave {I : Type} (τ : Λ → I)
    (ray : ∀ g : I → ComplexGL (Q × Bit), (∀ i, Uni (g i)) → V.pay (fun x => g (τ x)) 0)
    {δ : Λ → ℂ} {i j : Bit} (h : i ≠ j)
    {p : ℝ} (hp : V.pay (fun x => (1 : ComplexGL Q).kronecker (additive h (δ x))) p)
    (w : I → Q → ℂ) (hw : ∀ i q, ‖w i q‖ ≤ 2) :
    V.pay (fun x => block (fun q => additive h (w (τ x) q * δ x))) (2*p) := by
  choose a b e using fun y q => split_phase _ (hw y q)
  have half (a : I → Q → ℝ) :=
    V.conj0 (ray _ (fun y => .block fun q => (tick_su i (a y q)).1)) hp
  refine V.of_eq (V.mul (half a) (half b)) ?_ (by rw [two_mul])
  funext x
  simp only [Pi.mul_apply, Pi.inv_apply, ← block_const, ← map_inv, ← map_mul]
  apply congrArg block
  funext q
  simp only [Pi.mul_apply, Pi.inv_apply, diag_additive, tick_ratio h, e, add_mul, additive_add]

end cost

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
