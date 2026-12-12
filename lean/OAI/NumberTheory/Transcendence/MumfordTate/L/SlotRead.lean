module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.SlotModel
public import OAI.NumberTheory.Transcendence.MumfordTate.L.BlockGate

/-!
# Palettes for reading and bridging

This file carries out the flat-model good test: shortening transports and choosing
a finite key palette for the readings. It also computes the palettes of carries for
terminal letters. We also establish the ordinary bridge; see below.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Slot
open Curves Compiler Matrix PolyAction MatrixApprox
open scoped Matrix.Norms.Operator Kronecker

variable {T F Sh : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  {C : Core T F} {n : ℕ} [NeZero n] [Fintype Sh] [DecidableEq Sh] {q A : ℕ}

/-- One shot: a cast with specified label lifts. -/
structure Shot (C : Core T F) (n : ℕ) (Sh : Type) [Fintype Sh] [DecidableEq Sh] (q : ℕ) where
  X : Charts C n Sh
  d : Sh → T → ℚ
  z : T → ℂ

/-- Palette used for a letter with at most k polygonal edges. -/
abbrev Swatch (A k q : ℕ) := ↥(palette (A^(k+5)) q)

namespace Shot

variable (X : Shot C n Sh q)

def lift (s : Sh) : F ⊕ T → ℚ :=
  Sum.elim (fun i => pick q (QZ.ofZMod n (X.X.label s (.inl i)))) (X.d s)

def cast : Cast C n Sh :=
  ⟨X.X, X.z, fun s i => X.lift s (.inl i)⟩

lemma norm_l (s : Sh) : ‖X.cast.l s‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
  change ‖((pick q _ : ℚ) : ℂ)‖ ≤ _
  rw [Complex.norm_ratCast, ← Real.norm_eq_abs, Rat.norm_cast_real]
  exact (norm_pick_lt_one ..).le

def W (s : Sh) := samplePt C.P (X.d s) X.z

lemma pt (s : Sh) (y) :
    X.cast.pt s y = Sum.elim y (X.W s) - fun i => (X.lift s i : ℂ) := by
  apply join_eq
  · rfl
  change X.cast.top = ((fun j => (X.d s j : ℂ)) + X.cast.top - (fun j => (X.d s j : ℂ)))
  rw [add_sub_cancel_left]

/-- Carry for an integer test row, with the observation on a specific label-sheet. -/
def carry (s : Sh) (r : F ⊕ T → ℤ) (l : ℚ) :=
  l - (fun i => (r i : ℚ)) ⬝ᵥ X.lift s

lemma carry_complex (s : Sh) (r : F ⊕ T → ℤ) (l : ℚ) :
    (X.carry s r l : ℂ) = l - (fun i => (r i : ℂ)) ⬝ᵥ (fun i => (X.lift s i : ℂ)) := by
  simp [carry, dotProduct]

def label (s : Sh) := pick q (QZ.ofZMod n (X.X.residue s))

/-- Reader carry at a sheet for the letter transported by p. -/
def read (p : C.Loop) (s : Sh) :=
  X.carry s (C.readRow p) (X.label ((X.X.move p).symm s))

/-- Change-of-coordinates carry along p. -/
def slide (p : C.Loop) (s : Sh) (i : F) :=
  X.carry s ((C.M p).val (.inl i)) (X.lift (X.X.move p s) (.inl i))

def speaker (p : C.Loop) (s : Sh) :=
  Cast.voice (C.readC p) (C.writeCol p) (X.W s) (X.read p s)

lemma speaks (p : C.Loop) (s : Sh) (y) :
    (X.speaker p s).read y =
      C.readC p ⬝ᵥ X.cast.pt s y + X.cast.label q ((X.X.move p).symm s) := by
  rw [speaker, Cast.voice_read, pt, dotProduct_sub, read, carry_complex]
  change _ + (_ - C.readC p ⬝ᵥ _) = _
  rw [← add_sub_assoc, add_sub_right_comm]
  rfl

lemma speaks_changed (p : C.Loop) (s : Sh) (y) :
    (X.speaker p (X.X.move p s)).read ((X.cast.change p s).act y) =
      (X.cast.instr q s).read y := by
  rw [speaks, Equiv.symm_apply_apply]
  rw [show X.X.move p = X.cast.X.move p from rfl, X.cast.change_pt, dotProduct_mulVec,
    C.readC_eq, vecMul_vecMul, Units.inv_mul, vecMul_one, X.cast.instr_read]

lemma speaker_refl (h : X.X.Valid) (s : Sh) :
    X.speaker (.refl _) s = X.cast.instr q s := by
  have hh (y) : (X.speaker (.refl _) s).read y = (X.cast.instr q s).read y := by
    rw [speaks, C.readC_refl, h.move_refl, X.cast.instr_read]
    rfl
  refine Instr.ext ?_ ?_ (C.writeCol_refl)
  · exact congrArg (· ∘ Sum.inl) C.readC_refl
  · simpa [Instr.read] using hh 0

lemma offset (p : C.Loop) (s : Sh) :
    (X.cast.change p s).offset =
      (C.MC p).val.toBlocks₁₂ *ᵥ X.W s + (fun i => (X.slide p s i : ℂ)) := by
  have e : (fun i => (X.slide p s i : ℂ)) =
      X.cast.l (X.X.move p s) -
        ((C.MC p).val *ᵥ Sum.elim (X.cast.l s) (fun i => (X.d s i : ℂ))) ∘ Sum.inl := by

    rw [show Sum.elim (X.cast.l s) _ = (fun i => (X.lift s i : ℂ)) by funext i; cases i <;> rfl]
    funext i
    rw [slide, carry_complex]
    rfl
  rw [e, mul_elim, show X.W s = (fun i => (X.d s i : ℂ)) + X.cast.top from rfl, mulVec_add]
  dsimp only [Cast.change]
  rw [show X.X.move p = X.cast.X.move p from rfl]
  abel

variable (sc : Script T F) (a : ℕ → ℂ) (k : ℕ)

/-- Payload good letter on each sector. -/
lemma letter (i : ℕ) (p : C.Loop) :
    (X.cast.load q sc a k).letter i p p =
      layout (lane id fun s =>
        (X.speaker p s).mat (sc.op i) (a i) (width k i) (width k (i+1))) := by
  let d := width k i
  let e := width k (i+1)
  let P := X.cast.load q sc a k
  let U := layout (lane id fun s => (X.speaker p s).mat (sc.op i) (a i) d e)
  have h : P.model i * (((P.stage i).mon p)⁻¹.val ⊗ₖ 1) =
      (((P.stage (i+1)).mon p)⁻¹.val ⊗ₖ 1) * U := by
    simp only [P, Cast.load, U, Cast.inv_mon, lane_kron, ← layout_mul, lane_mul]
    congr 2
    funext s
    exact (Instr.equivariant _ _ (width_succ k i).ge (X.speaks_changed p s) rfl).symm
  rw [Payload.letter, warped, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← mul_kronecker_mul,
    Units.mul_inv, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

structure Sound (A : ℕ) : Prop where
  complexity : C.Complexity A
  valid : X.X.Valid
  lifts : Lifts A q X.X X.d

namespace Sound
variable {X : Shot C n Sh q} (h : X.Sound A)
include h

lemma move (p : C.Loop) (s : Sh) : X.W (X.X.move p s) = X.W s := by rw [W, h.lifts.1]; rfl

lemma lift (s : Sh) (i) : IsLift A q (QZ.ofZMod n (X.X.label s i)) (X.lift s i) := by
  cases i with
  | inl i => exact (isLift_pick ..).mono h.complexity.one_le
  | inr i => exact h.lifts.2 s i

lemma mem {k : ℕ} (s : Sh) {r : F ⊕ T → ℤ} {l : ℚ}
    (hr : ∀ i, ‖r i‖ ≤ (A:ℝ)^(k+2))
    (hl : IsLift A q (QZ.ofZMod n ((fun i => (r i : ZMod n)) ⬝ᵥ X.X.label s)) l) :
    X.carry s r l ∈ palette (A^(k+5)) q := by
  apply mem_palette.mpr
  have hh := IsLift.sum (s := Finset.univ) fun i _ => (h.lift s i).zsmul (r i)
  simp only [← map_zsmul, ← map_sum] at hh
  simp only [zsmul_eq_mul] at hh
  have hc := hl.sub hh
  rw [dotProduct, sub_self] at hc
  rw [Nat.cast_pow]
  refine hc.mono ?_

  have hA := h.complexity.one_le
  calc
    _ ≤ (A:ℝ)^(k+4) + (Fintype.card (F ⊕ T) : ℝ) * ((A:ℝ)^(k+2) * A) :=
      add_le_add (le_self_pow₀ hA (by omega)) (by
        rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun i _ => by gcongr; exact hr i)
    _ ≤ A^(k+4) + A * ((A:ℝ)^(k+2) * A) := by
      gcongr
      rw [Fintype.card_sum]
      exact h.complexity.dim
    _ = 2 * A^(k+4) := by ring
    _ ≤ _ := by
      rw [pow_succ' (A:ℝ) (k+4)]
      gcongr
      linarith [h.complexity.large]

end Sound
end Shot

open Curves.Kernel in
lemma read_bound (hc : C.Complexity A) {p : C.Loop} {R : ℝ} {k : ℕ}
    (hp : Short R k p) (i) : ‖C.readRow p i‖ ≤ (A:ℝ)^(k+2) := by
  rw [FlatData.readRow, ← C.M_symm]
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ ((A:ℝ) * A^k)
    (fun j _ => (norm_mul_le ..).trans (mul_le_mul (hc.reader j) (hc.loop hp.symm j i)
      (norm_nonneg _) (Nat.cast_nonneg _)))).trans ?_)
  rw [Finset.card_univ, Fintype.card_sum, nsmul_eq_mul, pow_succ', pow_succ']
  gcongr
  exact hc.dim

omit [NeZero n] in
lemma residue_move {X : Shot C n Sh q} (hx : X.X.Valid) (p : C.Loop) (s) :
    X.X.residue ((X.X.move p).symm s) =
      (fun i => (C.readRow p i : ZMod n)) ⬝ᵥ X.X.label s := by
  change X.X.residue ((X.X.move p)⁻¹ s) = _
  rw [← hx.move_symm, Charts.residue, hx.mon, FlatData.readMod, dotProduct_mulVec,
    FlatData.readRow, ← C.M_symm]
  congr 1
  funext i
  exact ((algebraMap ℤ (ZMod n)).map_vecMul (C.M p.symm).val C.R i).symm

namespace Shot.Sound
variable {X : Shot C n Sh q} (h : X.Sound A) {p : C.Loop} {R : ℝ} {k : ℕ}
include h
open Curves.Kernel

lemma read (hp : Short R k p) (s : Sh) : X.read p s ∈ palette (A^(k+5)) q := by
  have e := residue_move h.valid p s
  refine h.mem s (read_bound h.complexity hp) ?_
  rw [← e]
  exact (isLift_pick ..).mono h.complexity.one_le

lemma slide (hp : Short R k p) (s : Sh) (i) : X.slide p s i ∈ palette (A^(k+5)) q := by
  refine h.mem s (fun j => (h.complexity.loop hp (.inl i) j).trans
    (pow_le_pow_right₀ h.complexity.one_le (by omega))) ?_
  have hl := h.lift (X.X.move p s) (.inl i)
  rw [h.valid.mon] at hl
  exact hl

end Shot.Sound

/-! ## Fast probes and decoding -/

variable (S : C.Scout)

def probe (op : Op T F) : C.Loop :=
  match op with
  | .read _ i => S.u i
  | .write _ j => S.v j
  | _ => .refl _

def path (sc : Script T F) := probe S ∘ sc.op

lemma power_fast (h : 100 ≤ A) : A ^ 31 ≤ factor A :=
  (pow_le_pow_right₀ (by omega : 1 ≤ A) (by decide : 31 ≤ 200)).trans (Nat.lt_two_pow_self.le)

lemma fast_allow (h : 100 ≤ A) : A ≤ factor A :=
  (le_self_pow₀ (by omega : 1 ≤ A) (by decide : 31 ≠ 0)).trans (power_fast h)

lemma quick (hc : C.Complexity A) (hs : S.Fast A) {R : ℝ} (hR : factor A ≤ R)
    (op : Op T F) : Quick R (probe S op) := by
  have h1 := (Nat.cast_le (α := ℝ)).mpr (fast_allow hc.ge)
  have h2 := ((Nat.cast_le (α := ℝ)).mpr (power_fast hc.ge)).trans hR
  have hA := hc.ge
  have hp : (0:ℝ) < (A^31 : ℕ) := by positivity
  have hr : Quick R (.refl C.anchor) :=
    (Curves.Kernel.Short.refl hc.toJetGeometry.anchor).mono hc.pos (h1.trans hR) (Nat.zero_le _)
  cases op with
  | read _ i => exact (hs.1 i).mono hp h2
  | write _ j => exact (hs.2 j).mono hp h2
  | _ => exact hr

def ear (z : T → ℂ) (c : F ⊕ T → ℂ) (i : F ⊕ T) (y : F → ℂ) :=
  S.b i ⬝ᵥ Sum.elim y z + c i

def Solves (sc : Script T F) (c : F ⊕ T → ℂ) (a : ℕ → ℂ) :=
  ∀ z y x t, Cmd.exec sc.op (ear S z c) S.c a sc.len y (Sum.elim x t) =
    (t, Sum.elim (x-z) y)

lemma solves (sc : Script T F) (h : Programmable sc.op sc.len)
    (c : F ⊕ T → ℂ) : ∃ a, Solves S sc c a := by
  let L := of fun j i => S.b.repr (Pi.single (Sum.swap j) 1) i
  let d := -(L *ᵥ c)
  let M := of fun j i => S.c.repr (Pi.single j 1) i
  let E := max (max 1 ‖L‖) (max ‖d‖ ‖M‖)
  obtain ⟨a, -, -, ha⟩ := h L d M E
    (le_trans (le_max_left ..) (le_max_left ..))
    (fun i j => (entry_le_opNorm ..).trans ((le_max_right ..).trans (le_max_left ..)))
    (fun i => (norm_le_pi_norm d i).trans ((le_max_left ..).trans (le_max_right ..)))
    (fun i j => (entry_le_opNorm ..).trans ((le_max_right ..).trans (le_max_right ..)))
  refine ⟨a, fun z => ha _ _ z ?_ ?_⟩
  · intro y
    change L *ᵥ ((fun i => S.b i ⬝ᵥ Sum.elim y z) + c) + -(L *ᵥ c) = _
    rw [mulVec_add, add_neg_cancel_right]
    funext j
    simp only [mulVec, L, of_apply]

    rw [dotProduct]
    simp_rw [← smul_eq_mul, ← smul_dotProduct]
    rw [← sum_dotProduct, S.b.sum_repr, single_dotProduct, one_mul]
    cases j <;> rfl
  · intro j i
    by_cases h : i = j <;> simpa [M, Pi.single_apply, h] using congrFun (S.c.sum_repr (Pi.single j 1)) i

namespace Shot

variable (X : Shot C n Sh q)

def code (s : Sh) (i : F ⊕ T) : ℂ := X.read (S.u i) s

lemma probe_act (s : Sh) (op : Op T F) (a y m) :
    (X.speaker (probe S op) s).action op a y m = op.act (ear S (X.W s) (X.code S s)) S.c a y m := by
  cases op with
  | read j i =>
    simp only [probe, Instr.action, Cmd.act, speaker, Cast.voice_read, S.read]
    congr 1
    funext h
    split_ifs <;> rfl
  | write j i =>
    simp only [probe, Instr.action, Cmd.act, speaker, S.write]
    rfl
  | _ => rfl

lemma good (sc : Script T F) {a : ℕ → ℂ} {m : ℕ} (k : ℕ) (i : Fin m × Sh)
    (ha : Solves S sc (X.code S i.2) a) :
    Reads (display ((X.cast.load q sc a k).ideal m sc.len (path S sc)))
      Mon.val Mon.val Mon.val Mon.val i (X.W i.2) := by
  let L (j) (s) := (X.speaker (path S sc j) s).mat (sc.op j) (a j) (width k j) (width k (j+1))
  let U j := msteps (V := fun h => Sh × PM T F (width k h)) (fun h => lane id (L h)) j
  have he j : (X.cast.load q sc a k).word j (path S sc) (path S sc) = layout (U j) := by
    induction j with
    | zero => exact layout_one.symm
    | succ j ih =>
      rw [Payload.word, msteps, X.letter, ← Payload.word, ih, ← layout_mul]
      rfl

  have hr : Reads (U sc.len) Mon.val Mon.val Mon.val Mon.val i.2 (X.W i.2) := by
    refine reads_msteps_cmd (Y := fun j => Mon F (width k j)) (M := Mem T F k)
      (b := fun _ => Mon.val) (d := fun _ => Mon.val) ?_ (ha _)
    intro j _ y m'
    dsimp only
    refine Plays.of_block (L j i.2) (by simp [lane_apply])
      (fun s hs => by simp [lane_apply, Ne.symm hs]) ?_
    rw [← X.probe_act]
    exact Instr.row_mat _ _ _ (width_succ k j).ge ..
  rw [Payload.ideal, he]
  intro y x t
  rcases i with ⟨b,s⟩
  refine (hr y x t).lift (Prod.mk b) (fun _ _ e => congrArg Prod.snd e) ?_ ?_
  · intro k v u
    change (1 : Matrix (Fin m) (Fin m) ℂ) b b * _ = _
    rw [one_apply_eq, one_mul]; rfl
  · rintro ⟨b',s'⟩ h v u
    have hb : b ≠ b' := fun e => h ⟨s', Prod.ext e rfl⟩
    change (1 : Matrix (Fin m) (Fin m) ℂ) b b' * _ = _
    rw [one_apply_ne hb, zero_mul]

end Shot

open Fintype (card)

lemma swatch_card (h : 100 ≤ A) (k q : ℕ) :
    card (Swatch A k q) ≤ 2 ^ (A * (k+6) * 2) := by
  have hp : 0 < A := by omega
  rw [pow_mul, pow_mul, Fintype.card_coe]
  refine (card_palette _ _).trans (Nat.pow_le_pow_left ?_ _)
  calc
    _ ≤ (4 + 1) * A^(k+5) := by
      rw [add_mul, one_mul]; gcongr; exact Nat.one_le_pow _ _ hp
    _ ≤ A^(k+6) := by
      rw [pow_succ' A (k+5)]
      gcongr; omega
    _ ≤ _ := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

lemma keys (hc : C.Complexity A) :
    Nonempty ((F ⊕ T → Swatch A (A^31) q) ↪ Key A) := by
  have h := hc.ge
  have h1 : 1 ≤ A := by omega
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun, Fintype.card_fin]
  refine (Nat.pow_le_pow_left (swatch_card h ..) _).trans ?_
  rw [← pow_mul, factor]
  refine Nat.pow_le_pow_right (by decide) ?_

  calc
    _ ≤ A * A^32 * A * A := by
      apply Nat.mul_le_mul
      · apply Nat.mul_le_mul _ (by omega)
        apply Nat.mul_le_mul_left
        have ha : 6 ≤ A^31 := le_trans (show 6 ≤ A by omega) (le_self_pow₀ h1 (by decide))
        apply (Nat.add_le_add_left ha _).trans
        rw [← two_mul, pow_succ' A 31]
        exact Nat.mul_le_mul_right _ (by omega)
      · rw [Fintype.card_sum]
        exact hc.dim
    _ = A^35 := by ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

def Unlocks (sc : Script T F) (q : ℕ) (a : Key A → ℕ → ℂ) :=
  ∀ c : F ⊕ T → Swatch A (A^31) q,
    ∃ key, Solves S sc (fun i => ((c i).val : ℂ)) (a key)

lemma unlocks (hc : C.Complexity A) (sc : Script T F)
    (h : Programmable sc.op sc.len) (q : ℕ) :
    ∃ a : Key A → ℕ → ℂ, Unlocks S sc q a := by
  obtain ⟨e⟩ := keys (q := q) hc
  choose a ha using solves S sc h
  refine ⟨Function.extend e (fun c => a fun i => ((c i).val : ℂ)) 0, fun c => ⟨e c, ?_⟩⟩
  rw [e.injective.extend_apply]
  exact ha _

open Filter

lemma use_key {S : C.Scout} (hs : S.Fast A) {sc : Script T F} {a : Key A → ℕ → ℂ}
    (ha : Unlocks S sc q a) (X : Shot C n Sh q) (h : X.Sound A) (s : Sh) :
    ∃ key, Solves S sc (X.code S s) (a key) := by
  refine ha (fun i => ⟨X.read (S.u i) s, h.read (R := ((A^31:ℕ) :ℝ)) ?_ s⟩)
  simpa only [Quick, Nat.ceil_natCast] using hs.1 i

/-- Consolidate parameters of one request. We budget twice the requested
terminal precision, allowing for gauge losses and terminal drifts. -/
structure Plan (C : Core T F) where
  sc : Script T F
  t : Tape qbar
  scout : C.Scout
  A : ℕ
  R : ℝ
  H : ℝ
  K : ℝ
  ρ : ℝ
  q : ℕ
  k : ℕ
  d : ℕ
  cut : ℝ
  alpha : Alphabet C.toBase
  a : Key A → ℕ → ℂ
  work : GuaranteesAll sc.len (path scout sc) t d R H (2*K) ρ (reach H (2*K) ρ) cut alpha
  hc : C.Complexity A
  fast : scout.Fast A
  unlock : Unlocks scout sc q a
  len : sc.len ≤ A^5
  Rbig : factor A ≤ R
  Hbig : R ≤ H
  Kbig : H^2 ≤ K
  pos : 0 < ρ
  one : ρ ≤ 1
  kpos : 0 < k

namespace Plan
variable (P : Plan C)

def B := P.H * P.K / P.ρ
def J := reach P.H (2*P.K) P.ρ
def D := depthCost P.H P.K P.ρ

lemma two : 2 ≤ P.A := le_trans (by decide) P.hc.ge
lemma apos : 0 < (P.A:ℝ) := P.hc.pos
lemma AR : (P.A:ℝ) ≤ P.R := (Nat.cast_le.mpr (fast_allow P.hc.ge)).trans P.Rbig
lemma AH : (P.A:ℝ) ≤ P.H := P.AR.trans P.Hbig
lemma H100 : 100 ≤ P.H := P.hc.large.trans P.AH
lemma Hpos : 0 < P.H := (by norm_num : (0:ℝ) < 100).trans_le P.H100
lemma H1 : 1 ≤ P.H := (by norm_num : (1:ℝ) ≤ 100).trans P.H100
lemma K100 : 100 * P.H ≤ P.K := by
  apply le_trans _ P.Kbig; rw [sq]
  exact mul_le_mul_of_nonneg_right P.H100 P.Hpos.le
lemma HK : P.H ≤ P.K :=
  (le_self_pow₀ P.H1 (by decide : 2 ≠ 0)).trans P.Kbig
lemma K1 : 1 ≤ P.K := P.H1.trans P.HK
lemma Kpos : 0 < P.K := P.Hpos.trans_le P.HK

lemma KB : P.K ≤ P.B :=
  (le_mul_of_one_le_left P.Kpos.le P.H1).trans
    (le_div_self (mul_nonneg P.Hpos.le P.Kpos.le) P.pos P.one)
lemma AB : (P.A:ℝ) ≤ P.B := P.AH.trans (P.HK.trans P.KB)
lemma B100 : 100 ≤ P.B := P.hc.large.trans P.AB

lemma B1 : 1 ≤ P.B := P.K1.trans P.KB
lemma B2 : 2 ≤ P.B := by exact_mod_cast (Nat.cast_le.mpr P.two).trans P.AB
lemma Bpos : 0 < P.B := one_pos.trans_le P.B1

lemma Jeq : P.J = (2 * P.B)^100 := by unfold J reach B; congr 1; ring
lemma Deq : P.D = P.B^1000 := (pow_mul P.B 100 10).symm

lemma Jle : P.J ≤ P.B^200 := by
  rw [P.Jeq, pow_mul P.B 2 100, sq]
  have := P.Bpos
  gcongr
  exact P.B2

lemma BJ : P.B ≤ P.J := by
  have h := le_mul_of_one_le_left P.Bpos.le (by norm_num : (1:ℝ) ≤ 2)
  rw [P.Jeq]
  exact h.trans (le_self_pow₀ (P.B1.trans h) (by decide))
lemma Jpos : 0 < P.J := P.Bpos.trans_le P.BJ
lemma cpos : 0 < P.cut := P.Jpos.trans_le P.work.le

lemma quick_refl : Quick P.J (.refl C.anchor) :=
  (Curves.Kernel.Short.refl P.hc.toJetGeometry.anchor).mono P.apos (P.AB.trans P.BJ) (Nat.zero_le _)

structure Day (N : ℝ) (m : ℕ) : Prop where
  late : P.cut ≤ m
  gentle : Gentle C P.sc P.q P.k P.cut P.R N m
  room : 1 ≤ cap N m
  keys (w) (i) : i < P.sc.len → ‖P.a w i‖ ≤ cap N m

lemma days : ∀ᶠ N in atTop, ∀ᶠ m in atTop, P.Day N m := by
  filter_upwards [gentle_evt C P.sc P.q P.k P.cpos (P.hc.toJetGeometry.mono P.AR),
    eventually_gt_atTop 0] with N hg hn
  filter_upwards [hg, cap_large hn 1, eventually_all.mpr (fun w => eventually_all.mpr
      (fun i : Fin P.sc.len => cap_large hn ‖P.a w i‖)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop P.cut)] with m h r k l
  exact ⟨l,h,r,fun w i hi => k w ⟨i,hi⟩⟩

lemma capacity (Sh : Type) [Fintype Sh] :
    Cap (St F Sh P.k) (Mem T F P.k) P.sc.len (vol T F Sh P.A P.k) :=
  vol_cap P.two P.kpos P.len

namespace Day
variable {P : Plan C} {N : ℝ} {m : ℕ} (day : P.Day N m) {phys : Bool}
include day

lemma run {X : Shot C n Sh P.q} (hx : X.X.Valid)
    (ho : Okay phys P.d P.cut (cap N m) X.X) (hz : ‖X.z‖ ≤ cap N m)
    {a : ℕ → ℂ} (ha : ∀ i, i < P.sc.len → ‖a i‖ ≤ cap N m) :
    Guarantees P.sc.len (path P.scout P.sc) P.t P.d P.R P.H (2*P.K) P.ρ P.J P.cut P.alpha
      (X.cast.load P.q P.sc a P.k) (gauges phys X.X P.k) m (vol T F Sh P.A P.k) :=
  P.work.run day.late (P.capacity Sh)
    (day.gentle X.cast hx ho hz (fun s => (X.norm_l s).trans day.room) a ha)

lemma ready (X : Shot C n Sh P.q) (h : X.Sound P.A)
    (ho : Okay phys P.d P.cut (cap N m) X.X) (hz : ‖X.z‖ ≤ cap N m) :
    Ready (P.ρ * m * vol T F Sh P.A P.k) P.R X.W
      (fun w => X.X.raw P.q X.z P.sc (P.a w) P.k P.t.here m) := by
  choose key hk using use_key P.fast P.unlock X h
  refine ⟨key, fun w => ?_⟩
  have g := day.run h.valid ho hz (day.keys w)
  exact ⟨_,_,_,g.good,g.ideal, fun i e => X.good P.scout P.sc P.k i (e ▸ hk i.2)⟩

end Day
end Plan

end OAI.NumberTheory.Transcendence.MumfordTate.L.Slot

/-!
# Bridges in ordinary slots

Shift from a label block to the one with a nearby top label.
Upon transport by any loop this induces a pairing of sheets with a certain
rational displacement, and a translation of bottom variables (the latter
only in the unrounded case). Away from a single thin exceptional set in
the source, the indicated pairing agrees on all readings for all short loops,
enough for the payload bridge test.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Slot
open Curves Compiler Matrix PolyAction MatrixApprox
open scoped Matrix.Norms.Operator Kronecker

namespace Cut

/-- Correction for exact readings; rounded readings should not move. -/
def fix (q : ℕ) : ℚ := if q = 0 then 1 else 0

abbrev scale (q : ℕ) := max q 1

lemma rep_shift {x : QZ} {d : ℚ} (hl : 0 ≤ x.rep + d) (hr : x.rep + d < 1) :
    (x + QZ.mk d).rep = x.rep + d := by
  simpa only [map_add, QZ.mk_rep] using QZ.rep_mk hl hr

lemma rep_phase (q : ℕ) (x : QZ) :
    (q • x).rep = q * x.rep - ⌊q * x.rep⌋ := by
  have h := QZ.rep_mk (Int.fract_nonneg (q * x.rep)) (Int.fract_lt_one _)
  rwa [Int.fract, map_sub, QZ.mk_intCast, sub_zero, ← nsmul_eq_mul, map_nsmul,
    QZ.mk_rep] at h

lemma safe (q : ℕ) (x : QZ) (d : ℚ)
    (hl : 0 ≤ (scale q • x).rep + scale q * d)
    (hr : (scale q • x).rep + scale q * d < 1) :
    pick q (x + QZ.mk d) = pick q x + fix q * d := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [scale] at hl hr
    simpa [fix] using rep_shift hl hr
  simp only [scale, max_eq_left (show 1 ≤ q from hq), rep_phase, sub_add_eq_add_sub,
    ← mul_add] at hl hr

  have qp : 0 < (q:ℚ) := by positivity
  have e : ⌊q * (x.rep + d)⌋ = ⌊q * x.rep⌋ := Int.floor_eq_iff.mpr (by constructor <;> linarith)
  have h : q * (x.rep + d) < q := by
    rw [← Int.cast_natCast (R := ℚ) q, ← Int.floor_lt, Int.cast_natCast, e, Int.floor_lt,
        Int.cast_natCast]
    exact mul_lt_of_lt_one_right qp x.rep_lt_one
  have h' := Int.floor_nonneg.mpr (mul_nonneg qp.le x.rep_nonneg)
  rw [← e, Int.floor_nonneg] at h'
  rw [pick, pick, rep_shift (nonneg_of_mul_nonneg_right h' qp)
        ((mul_lt_mul_iff_right₀ qp).mp (by simpa using h)), e]
  simp [fix, hq.ne']

lemma rep_floor (x : QZ) (d : ℚ) :
    (x + QZ.mk d).rep = x.rep + d - ⌊x.rep + d⌋ := by
  have h := QZ.rep_mk (Int.fract_nonneg (x.rep + d)) (Int.fract_lt_one _)
  rwa [Int.fract, map_sub, QZ.mk_intCast, sub_zero, map_add, QZ.mk_rep] at h

/-- Exact telescoping bound, if shift attainable by permutation. -/
lemma count {S : Type} [Fintype S] (x : S → QZ) (δ : ℚ) (hd : 0 ≤ δ)
    (f : Equiv.Perm S) (hf : ∀ s, x (f s) = x s + QZ.mk δ) :
    ∃ bad : Finset S, (bad.card:ℚ) ≤ Fintype.card S * (2*δ) ∧
      ∀ s, s ∉ bad → δ ≤ (x s).rep ∧ (x s).rep + δ < 1 := by
  let clean (s : S) := δ ≤ (x s).rep ∧ (x s).rep + δ < 1
  classical
  refine ⟨Finset.univ.filter (fun s => ¬clean s), ?_, fun s h => not_not.mp
    (fun g => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩))⟩
  rw [← Finset.sum_boole]
  calc
    _ ≤ ∑ s : S, (2*δ - (x (f s)).rep + (x (f.symm s)).rep) := by
      refine Finset.sum_le_sum fun s _ => ?_

      have g : x (f.symm s) = x s + QZ.mk (-δ) := by
        rw [map_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, ← hf, f.apply_symm_apply]
      rw [hf, g, rep_floor, rep_floor]
      have hp := Int.floor_nonneg.mpr (add_nonneg (x s).rep_nonneg hd)
      have hn : ⌊(x s).rep + -δ⌋ ≤ 0 :=
        Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith [(x s).rep_lt_one]))
      have : 0 ≤ (⌊(x s).rep + δ⌋ : ℚ) := by exact_mod_cast hp
      have : (⌊(x s).rep + -δ⌋ : ℚ) ≤ 0 := by exact_mod_cast hn
      split
      · next h =>
        rcases not_and_or.mp h with h | h
        · have ht : ⌊(x s).rep + -δ⌋ < 0 :=
            Int.floor_lt.mpr (by push_cast; linarith)
          have : (⌊(x s).rep + -δ⌋ : ℚ) ≤ -1 := by exact_mod_cast (show _ from Int.le_sub_one_of_lt ht)
          linarith
        · have ht : 1 ≤ ⌊(x s).rep + δ⌋ := Int.le_floor.mpr (by simpa using h)
          have : 1 ≤ (⌊(x s).rep + δ⌋ : ℚ) := by exact_mod_cast ht
          linarith
      · linarith
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Equiv.sum_comp f (fun s => (x s).rep), f.symm.sum_comp (fun s => (x s).rep)]
      simp

end Cut

variable {T F Sh : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  {C : Core T F} {n : ℕ} [NeZero n] [Fintype Sh] [DecidableEq Sh] {q : ℕ}
open Cut Fintype

lemma difference {I : Type} [Fintype I] (r : I → ℤ) {s t : I → ZMod n} {d : I → ℚ}
    (h : ∀ i, QZ.mk (d i) = QZ.ofZMod n (t i) - QZ.ofZMod n (s i)) :
    let u := fun i => (r i : ZMod n)
    QZ.ofZMod n (u ⬝ᵥ t) = QZ.ofZMod n (u ⬝ᵥ s) + QZ.mk ((fun i => (r i : ℚ)) ⬝ᵥ d) := by
  simp [dotProduct, ← zsmul_eq_mul, h, smul_sub, Finset.sum_sub_distrib]

namespace Plan
variable (P : Plan C)

def stretch := P.A^(⌈P.J⌉₊ + 3)

/-- The sensitivity budget beats the loop growth bound. -/
lemma margin :
    2 * P.J * P.A^2 * P.stretch ≤ Real.exp P.D := by
  have ha := P.apos
  have hj := P.Jpos
  unfold stretch
  rw [Nat.cast_pow]
  calc
    _ ≤ Real.exp 2 * Real.exp P.J * (Real.exp P.A)^2 *
        (Real.exp P.A)^(⌈P.J⌉₊+3) := by
      have he (x) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      gcongr <;> exact he _
    _ = Real.exp (2 + P.J + 2 * P.A + (⌈P.J⌉₊ + 3 : ℝ)*P.A) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add]
      push_cast; rfl

    _ ≤ _ := by
      rw [Real.exp_le_exp]
      have h1 : (100:ℝ) ≤ P.J := P.B100.trans P.BJ
      have h2 : (100:ℝ) ≤ P.A := P.hc.large
      have h3 := Nat.ceil_lt_add_one hj.le
      calc
        _ ≤ 4 * P.J * P.A := by nlinarith
        _ ≤ P.B * P.B^200 * P.B := by
          have := P.Bpos
          gcongr
          · linarith [P.B100]
          · exact P.Jle
          · exact P.AB
        _ ≤ _ := by
          rw [P.Deq, ← pow_succ', ← pow_succ]
          exact pow_le_pow_right₀ P.B1 (by decide)

abbrev Sheet (F : Type) (n : ℕ) := F → ZMod n

lemma boundary [Nonempty T] (X : Charts C n (Sheet F n)) (u : T → ZMod n)
    (hx : ∀ s, X.label s = Sum.elim s u)
    (v : T → ℚ) (hv : ∀ j, ∃ a, QZ.mk (v j) = QZ.ofZMod n a)
    (hs : ‖v‖ ≤ driftBound P.H P.K P.ρ P.q) :
    ∃ bad : Finset (Sheet F n),
      (bad.card:ℝ) * P.J ≤ card (Sheet F n) ∧
      ∀ s ∉ bad, ∀ d : ℚ, ‖d‖ ≤ P.stretch * ‖v‖ →
        let r := QZ.ofZMod n (X.residue s)
        pick P.q (r + QZ.mk d) = pick P.q r + fix P.q * d := by

  obtain ⟨i,hi⟩ := C.reader_ne
  let R := C.R (.inl i)
  obtain ⟨t,ht,tt,a,ha⟩ : ∃ t : ℚ, 0 ≤ t ∧ (t:ℝ) = ‖v‖ ∧ ∃ a, QZ.mk t = QZ.ofZMod n a := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) Finset.univ_nonempty
    obtain ⟨a,ha⟩ := hv j
    refine ⟨|v j|, abs_nonneg _, ?_, ?_⟩
    · rw [Rat.cast_abs, ← Real.norm_eq_abs, Rat.norm_cast_real]
      exact (norm_le_pi_norm v j).antisymm
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => hj k (Finset.mem_univ k))
    · rcases abs_choice (v j) with h|h
      · exact ⟨a, by rw [h, ha]⟩
      · exact ⟨-a, by rw [h, map_neg, ha, map_neg]⟩
  let Q := scale P.q
  let r s := QZ.ofZMod n (X.residue s)
  let w := P.stretch • (R • a)
  let f := Equiv.addRight (Pi.single i w : Sheet F n)
  let δ : ℚ := Q * R^2 * P.stretch * t
  have he (s) : Q • r (f s) = Q • r s + QZ.mk δ := by

    have hg : X.label (f s) = X.label s + Pi.single (.inl i) w := by
      rw [hx, hx]
      funext k
      cases k <;> simp [f, Pi.single_apply]
    unfold r
    rw [Charts.residue, hg, FlatData.readMod, dotProduct_add, dotProduct_single,
      map_add, smul_add]
    change _ + Q • QZ.ofZMod n ((R:ZMod n) * w) = _
    rw [show δ = Q • (R • (P.stretch • (R • t))) by
      simp only [δ, zsmul_eq_mul, nsmul_eq_mul]; ring]
    simp only [w, ← zsmul_eq_mul, map_zsmul, map_nsmul, ha]
    rfl
  obtain ⟨bad,hb,hgood⟩ := Cut.count (fun s => Q • r s) δ (by unfold δ; positivity) f he
  refine ⟨bad, ?_, fun s hs' d hd => ?_⟩
  · have hj := P.Jpos
    suffices h : 2*(δ:ℝ)*P.J ≤ 1 by
      have hg : (bad.card:ℝ) ≤ card (Sheet F n) * (2*(δ:ℝ)) := by exact_mod_cast hb
      exact (mul_le_mul_of_nonneg_right hg hj.le).trans
        (by rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) h)
    have hR : (R:ℝ)^2 ≤ (P.A:ℝ)^2 := by
      rw [← sq_abs, ← Real.norm_eq_abs, Int.norm_cast_real]
      exact pow_le_pow_left₀ (norm_nonneg _) (P.hc.reader _) _
    have hq : (Q:ℝ) ≤ P.q + 1 := by exact_mod_cast show Q ≤ P.q + 1 by unfold Q scale; omega

    have hv : (Q:ℝ) * t ≤ Real.exp (-P.D) := by
      rw [tt]
      exact (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans
        ((le_div_iff₀' (by positivity : 0 < (P.q:ℝ)+1)).mp hs)
    calc
      _ = 2 * P.J * (R:ℝ)^2 * P.stretch * ((Q:ℝ) * t) := by unfold δ; push_cast; ring
      _ ≤ 2 * P.J * (P.A:ℝ)^2 * P.stretch * Real.exp (-P.D) := by
        apply mul_le_mul _ hv (by positivity) (by positivity)
        gcongr ?_ * _
        exact mul_le_mul_of_nonneg_left hR (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_right P.margin (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  · have hR : (1:ℚ) ≤ (R:ℚ)^2 := by
      exact_mod_cast Int.add_one_le_iff.mpr (sq_pos_of_ne_zero hi)
    rw [← tt, ← Rat.norm_cast_real, Real.norm_eq_abs] at hd
    have hd' : |d| ≤ P.stretch * t := by exact_mod_cast hd
    have hr : |Q * d| ≤ δ := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      apply (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg Q)).trans
      unfold δ; rw [← mul_assoc]
      gcongr
      exact le_mul_of_one_le_right (Nat.cast_nonneg Q) hR
    obtain ⟨hl,hu⟩ := hgood s hs'
    have g := abs_le.mp hr
    exact Cut.safe P.q (r s) d (by change 0 ≤ (Q • r s).rep + Q * d; linarith)
      ((add_le_add le_rfl g.2).trans_lt hu)

variable {X Y : Shot C n (Sheet F n) P.q}
  {u u' : T → ZMod n}

omit [DecidableEq F] [DecidableEq T] in
lemma voice_ext (r : F ⊕ T → ℂ) (w : F → ℂ) (z z' : T → ℂ) (c c' : ℂ)
    (h : (Cast.voice r w z c).read 0 = (Cast.voice r w z' c').read 0) :
    Cast.voice r w z c = Cast.voice r w z' c' :=
  Instr.ext rfl (by simpa [Instr.read] using h) rfl

lemma aligned [Nonempty T] (hx : X.X.Valid) (hy : Y.X.Valid)
    (hu : ∀ s, X.X.label s = Sum.elim s u)
    (hu' : ∀ s, Y.X.label s = Sum.elim s u')
    (h : Drift C P.q (driftBound P.H P.K P.ρ P.q) u u' X.z Y.z) :
    ∃ bad : Finset (Sheet F n),
      (bad.card:ℝ) * P.J ≤ card (Sheet F n) ∧
      ∀ p : C.Loop, Quick P.J p →
        ∀ s, X.X.move p s ∉ bad → X.speaker p.symm s = Y.speaker p.symm s := by
  obtain ⟨v,ev,hv,hz⟩ := h
  obtain ⟨bad,hb,hcut⟩ := P.boundary X.X u hu v
    (fun j => ⟨u' j - u j, by rw [map_sub]; exact congrFun ev j⟩) hv

  refine ⟨bad, hb, fun p hp s hs => ?_⟩
  let w : F ⊕ T → ℚ := Sum.elim 0 v
  have hw i : ‖w i‖ ≤ ‖v‖ := by
    cases i with
    | inl => simp [w]
    | inr j => exact norm_le_pi_norm v j
  let d := (fun i => (C.readRow p.symm i : ℚ)) ⬝ᵥ w
  have hd : ‖d‖ ≤ P.stretch * ‖v‖ := by
    refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _
      ((P.A:ℝ)^(⌈P.J⌉₊+2) * ‖v‖) ?_).trans ?_)
    · intro i _
      rw [norm_mul, Int.norm_cast_rat]
      exact mul_le_mul (read_bound P.hc (Curves.Kernel.Short.symm hp) i) (hw i)
        (norm_nonneg _) (by positivity)
    · rw [Finset.card_univ, card_sum, nsmul_eq_mul, ← mul_assoc, stretch, Nat.cast_pow,
        pow_succ' (P.A:ℝ) (⌈P.J⌉₊+2)]
      gcongr
      exact P.hc.dim
  let sx := (X.X.move p.symm).symm s
  let sy := (Y.X.move p.symm).symm s
  have hsx : sx ∉ bad := by simpa [sx, hx.move_symm]
  have he : QZ.ofZMod n (Y.X.residue sy) = QZ.ofZMod n (X.X.residue sx) + QZ.mk d := by
    unfold sx sy
    rw [residue_move hx, residue_move hy, hu, hu']
    refine difference _ ?_
    rintro (i|j)
    · simp [w]
    · exact congrFun ev j

  let r : ℂ := fix P.q
  have ep : Y.cast.label P.q sy = X.cast.label P.q sx + r * d := by
    have hc := hcut sx hsx d hd
    dsimp only at hc
    rw [← he] at hc
    change ((pick P.q (QZ.ofZMod n (Y.X.residue sy))) : ℂ) = _
    rw [hc, Rat.cast_add, Rat.cast_mul]
    rfl
  have et : Y.cast.top = X.cast.top - r • (fun j => (v j : ℂ)) := by
    by_cases hq : P.q = 0 <;>
      simp only [Cast.top, Shot.cast, hz, ite_eq_left, hq, r, fix] <;>
      simp [mulVec_sub]
  have el : Y.cast.l s = X.cast.l s := by simp [Shot.cast, Shot.lift, hu, hu']
  let wc := fun i => (w i : ℂ)
  have ept : Y.cast.pt s 0 = X.cast.pt s 0 - r • wc := by
    funext i
    cases i <;> simp [Cast.pt, wc, w, el, et]
  have ed : (d:ℂ) = C.readC p.symm ⬝ᵥ wc := by simp [d, dotProduct, FlatData.readC, wc]
  have hsp : (X.speaker p.symm s).read 0 = (Y.speaker p.symm s).read 0 := by
    rw [X.speaks, Y.speaks, ep, ept, dotProduct_sub, dotProduct_smul, smul_eq_mul, ed]
    abel
  unfold Shot.speaker at hsp ⊢
  exact voice_ext _ _ _ _ _ _ hsp

end Plan

lemma defect_letter {B : Base} {S M : ℕ → Type}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
    {a b : Payload B S M}
    (ha : ∀ i, (a.stage i).Valid) (hb : ∀ i, (b.stage i).Valid)
    (i : ℕ) (p : B.Loop) :
    a.defect b 1 i p =
      warped ((b.stage (i+1)).mon p).val
        (a.letter i p.symm p.symm - b.letter i p.symm p.symm)
        ((a.stage i).mon p)⁻¹.val := by
  have hs (F G) (U V : Matrix (S (i+1) × M (i+1)) (S i × M i) ℂ) :
      warped (Y' := S (i+1)) (X' := S i) F (U-V) G = warped F U G - warped F V G := by
    simp [warped, Matrix.mul_sub, Matrix.sub_mul]
  rw [hs, Payload.letter, Payload.letter, warped_warped, warped_warped]
  simp only [(ha _).mon_symm, (hb _).mon_symm, inv_inv, Units.mul_inv]
  simp only [Payload.defect, Payload.via, warped, Pi.one_apply, mul_one, Units.val_mul,
    one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

def patch {S U M : Type} [DecidableEq S] [DecidableEq U] [DecidableEq M]
    (bad : Finset S) : Matrix ((S × U) × M) ((S × U) × M) ℂ :=
  diagonal fun i => if i.1.1 ∈ bad then 1 else 0

lemma patch_low {S U M : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    [Fintype M] [DecidableEq M] {bad : Finset S} {D J : ℝ} (hJ : 0 < J)
    (hb : (bad.card:ℝ) * J ≤ card S) (hc : (card ((S × U) × M):ℝ) ≤ D) :
    LowRank (D/J) (patch (U:=U) (M:=M) bad) := by
  classical
  rw [LowRank, patch, rank_diagonal, card_subtype]
  have he :
      (Finset.univ.filter fun i : (S × U) × M =>
        (if i.1.1 ∈ bad then (1:ℂ) else 0) ≠ 0) =
      (bad ×ˢ Finset.univ) ×ˢ Finset.univ := by ext; simp
  rw [he, Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
    Nat.cast_mul, Nat.cast_mul, le_div_iff₀ hJ, mul_right_comm _ _ J, mul_right_comm _ _ J]
  apply le_trans _ hc
  rw [card_prod, card_prod, Nat.cast_mul, Nat.cast_mul]
  gcongr

lemma patch_fix {S U U' M M' : Type} [DecidableEq S] [Fintype S]
    [DecidableEq U] [Fintype U] [DecidableEq M] [Fintype M]
    (bad : Finset S) (f : S → S)
    (A B : S → Matrix (U' × M') (U × M) ℂ)
    (Z : S → Matrix U U ℂ) (h : ∀ s, f s ∉ bad → A s = B s) :
    let T := (layout (lane id A) - layout (lane id B)) * (lane f Z ⊗ₖ (1 : Matrix M M ℂ))
    T * patch bad = T := by
  dsimp only
  rw [Matrix.sub_mul, lane_kron, ← layout_mul, ← layout_mul, lane_mul, lane_mul]
  ext i j
  rw [patch, mul_diagonal]
  split
  · rw [mul_one]
  · next hj =>
      rw [mul_zero, Matrix.sub_apply]
      simp only [layout, submatrix_apply, Equiv.prodAssoc_apply, lane_apply, Function.comp_id]
      split
      · next e =>
        rw [h i.1.1 (e ▸ hj), sub_self]
      · rw [sub_self]

namespace Plan
variable (P : Plan C) [Nonempty T]

lemma linked {X Y : Shot C n (Sheet F n) P.q} {u u' : T → ZMod n}
    (hx : X.X.Valid) (hy : Y.X.Valid)
    (hu : ∀ s, X.X.label s = Sum.elim s u)
    (hu' : ∀ s, Y.X.label s = Sum.elim s u')
    (h : Drift C P.q (driftBound P.H P.K P.ρ P.q) u u' X.z Y.z)
    (a : ℕ → ℂ) (m : ℕ) :
    (X.cast.load P.q P.sc a P.k).Linked (Y.cast.load P.q P.sc a P.k)
      P.sc.len (vol T F (Sheet F n) P.A P.k) P.J (m/P.cut) := by
  obtain ⟨bad,hb,hal⟩ := P.aligned hx hy hu hu' h
  refine ⟨1, fun i _ => BothLE.one.mono
    (Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) P.cpos.le)), fun i hi =>
      ⟨patch bad, patch_low P.Jpos hb (P.capacity _ i hi.le), fun p hp => ?_⟩⟩
  rw [defect_letter, X.letter, Y.letter, warped, Matrix.mul_assoc _ (_ - _), Matrix.mul_assoc]
  · congr 1
    dsimp only [Cast.load]
    rw [Cast.inv_mon]
    exact patch_fix _ _ _ _ _ (fun s hs => congrArg (fun I : Instr F ℂ => I.mat
      (P.sc.op i) (a i) (width P.k i) (width P.k (i+1))) (hal p hp s hs))
  · exact fun j => X.cast.stage_valid _ hx
  · exact fun j => Y.cast.stage_valid _ hy

lemma Day.ordinary {P : Plan C} {N : ℝ} {m : ℕ} (day : P.Day N m)
    (X : Family C n) (hx : ∀ u, (X u).Valid) (hn : Numbered X)
    (ho : ∀ u, Okay false P.d P.cut (cap N m) (X u)) :
    Ordinary P.A P.H P.K P.ρ P.q P.k P.sc P.t N m X where
  small σ u {a} ha {z} hz :=
    (day.run (X := ⟨X u,0,z⟩) (hx u) (ho u) hz (fun i _ => ha i)).ordinary_small rfl σ
  bridge σ {u u'} {a} ha {z z'} hz hz' h := by
    let x : Shot C n (Sheet F n) P.q := ⟨X u,0,z⟩
    let y : Shot C n (Sheet F n) P.q := ⟨X u',0,z'⟩
    have g := day.run (X := x) (hx u) (ho u) hz (fun i _ => ha i)
    have mild := day.gentle y.cast (hx u') (ho u') hz'
      (fun s => (y.norm_l s).trans day.room) a (fun i _ => ha i)
    obtain ⟨b,c,-,-,hg⟩ := g.bridge rfl _ mild
      (P.linked (X := x) (Y := y) (hx u) (hx u') (hn _) (hn _) h a m) σ
    exact ⟨b,c,hg.mono le_rfl (by nlinarith [P.Kpos])⟩

end Plan

end OAI.NumberTheory.Transcendence.MumfordTate.L.Slot
