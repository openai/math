module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.API

/-!
# Real tile helper lemmas
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

open ArithmeticGeometry.Langlands

open Real

section Numbers

variable {M : Mission}

lemma card_axis (M : Mission) : Nat.card (Axis M) = M.r + 1 := by
  simp [Nat.card_eq_fintype_card, Axis, Tile.Axis]

lemma card_digit (b : ℕ) : Nat.card (digit b) = 2 ^ b := by
  change Nat.card (Digit b) = _
  rw [Nat.card_eq_fintype_card, Digit.card]

lemma card_prod (X Y : Alphabet) :
    Nat.card (X.prod Y) = Nat.card X * Nat.card Y := Nat.card_prod X Y

lemma card_tier (r c : ℕ) :
    Nat.card (Tile.Tier r c) = (2 ^ c) ^ (r+1) := by
  simp [Nat.card_eq_fintype_card, Tile.Tier, pow_succ']

lemma log_digit (b : ℕ) : log (Nat.card (digit b)) = scale b := by
  rw [card_digit]; simp [scale, Digit.N]

lemma scale_bits (b : ℕ) : scale b = b * log 2 := log_pow ..

lemma scale_nonneg (b : ℕ) : 0 ≤ scale b := log_nonneg (Digit.one_le_N _)

namespace Sheet

variable (S : Sheet M)

lemma cast_n : (S.n : ℝ) = Digit.N (S.c + S.f) := by simp [n, Digit.N]

lemma log_n : log S.n = scale S.c + scale S.f := by
  rw [cast_n, Digit.N_add, log_mul (Digit.N_pos _).ne' (Digit.N_pos _).ne']
  rfl

lemma Valid.prec_pos {k : ℝ} {B : Pack.Box ℝ} {prec : ℝ} {S : Sheet M}
    (h : S.Valid k B prec) : 0 < prec := h.box.pos.trans_le h.depth

lemma card_C : Nat.card S.C = (2 ^ S.c) ^ (M.r+1) := card_tier ..
lemma card_F : Nat.card S.F = (2 ^ S.f) ^ (M.r+1) := card_tier ..
lemma card_Z : Nat.card S.Z = S.n := by
  rw [Z, card_prod, card_digit, card_digit, ← pow_add]

lemma card_Y : Nat.card S.Y = S.n ^ M.r := by
  change Nat.card (Fin M.r → S.Z) = _
  rw [Nat.card_fun, S.card_Z, Nat.card_fin]

lemma card_core : Nat.card S.Core = S.n ^ (M.r+1) := by
  rw [Core, card_prod, S.card_C, S.card_F, ← mul_pow, ← pow_add]

lemma card_word : Nat.card S.Word = S.n ^ (M.r+1) :=
  (Nat.card_congr S.word.symm).trans S.card_core

lemma log_C : log (Nat.card S.C) = (M.r+1) * scale S.c := by
  rw [card_C, Nat.cast_pow, log_pow]
  simp only [scale,Digit.N,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]

end Sheet

namespace Setup

variable {S : Sheet M} {V A : Alphabet} (a : Setup S V A)

lemma prize_nonneg : 0 ≤ a.prize := a.D.level_nonneg _

lemma full : a.D.f = (M.r+1) * (a.amp ^ 2 * log S.n) + a.prize := by
  change a.D.level (S.Core.prod V) = _
  rw [Drum.level_prod]
  refine congrArg₂ _ ?_ rfl
  change a.amp ^ 2 * log (Nat.card S.Core) = _
  rw [S.card_core, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_one]; ring

lemma base : a.D.l = (M.r+1) * (a.amp ^ 2 * scale S.c) + a.prize := by
  change a.D.level (S.C.prod V) = _
  rw [Drum.level_prod]
  refine congrArg₂ _ ?_ rfl
  change a.amp ^ 2 * log (Nat.card S.C) = _
  rw [S.log_C]; ring

lemma f_le {k : ℝ} {B : Pack.Box ℝ} {prec : ℝ} (h : S.Valid k B prec) :
    a.D.f ≤ (M.r+1) * (a.amp ^ 2 * (prec+1)) + a.prize := by
  rw [a.full]
  gcongr
  exact h.fine.2

lemma l_le {k : ℝ} {B : Pack.Box ℝ} {prec : ℝ} (h : S.Valid k B prec) :
    a.D.l ≤ (M.r+1) * (a.amp ^ 2 * (B.m+1)) + a.prize := by
  rw [a.base]
  gcongr
  exact h.coarse.2

variable (L : Stage M) (d : ℕ)

lemma level_high (b : Band) (live : Bool) :
    (a.high L d b live).level = a.amp ^ 2 * scale S.f := by
  change a.amp ^ 2 * log (Nat.card (digit S.f)) = _
  rw [log_digit]

lemma level_probe (b : Band) (u : V → ℝ) :
    (a.probe L d b u).level = a.D.f - a.prize := by
  rw [full, add_sub_cancel_right]
  change a.amp ^ 2 * log (Nat.card S.Word) = _
  rw [S.card_word, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_one]; ring

lemma size_high : (a.highTex L d).Size := by
  change Nat.card (digit S.f) ^ Nat.card (Axis M) * Nat.card S.C =
    Nat.card S.Core ^ 1
  rw [card_axis, card_digit, S.card_C, ← mul_pow, mul_comm (2^S.f), ← pow_add,
    pow_one, S.card_core]

lemma twoK : Nat.card (digit S.c) * Nat.card S.K = Nat.card S.Core :=
  (card_prod (digit S.c) S.K).symm.trans (Nat.card_congr
    (S.word.trans (S.tile.lowClear 0)).symm)

lemma size_low : (a.lowTex L d).Size := by
  change Nat.card S.K ^ Nat.card (Axis M) * Nat.card S.C =
    Nat.card S.Core ^ Nat.card (Axis M)
  rw [mul_comm, card_axis, S.card_C, ← card_digit, ← mul_pow, twoK]

end Setup

end Numbers

section Probe

variable {M : Mission} {S : Sheet M} {V A : Alphabet}

/-- The probe overwrites the word along a bonus-dependent vector shear
which respects the coarse tier. Thus despite cooling the bonus,
it has the required coarse packing property. -/
lemma Setup.probe_kept (a : Setup S V A) (L : Stage M) (d : ℕ) (b : Band) (u : V → ℝ) :
    (a.probe L d b u).Kept := by
  intro i
  let v := L.dir .low b d i
  let mask (s : V) : Tile.Tier M.r S.c :=
    (0, fun j => (Tile.Cell.floor S.c S.f (v j * u s)).1)
  let rot (s : V) : Equiv.Perm (Tile.Tier M.r S.c) :=
    { toFun := fun z => (z.1, z.2 - (mask s).2)
      invFun := fun z => (z.1, z.2 + (mask s).2)
      left_inv := fun _ => Prod.ext rfl (sub_add_cancel ..)
      right_inv := fun _ => Prod.ext rfl (add_sub_cancel_right ..) }
  let t : Port S.C a.D.baseTier :=
    { get := fun x => rot x.2 x.1
      put := fun x y => ((rot x.2).symm y,x.2)
      get_put := fun x y => Equiv.apply_symm_apply (rot x.2) y
      put_get := fun x => Prod.ext (Equiv.symm_apply_apply ..) rfl
      put_put := fun _ _ _ => rfl }
  refine ⟨S.C, t, ?_, ?_, ?_⟩
  · intro x y e
    exact congrArg (fun w : Tile.Word M.r S.c S.f => Tile.coarse w) e
  · intro x y e h
    apply ((S.word.prodCongr (Equiv.refl _)).trans (Tile.probePerm v u)).injective
    have h' := congrArg Prod.snd h
    exact Prod.ext e h'
  · change Nat.card S.Word * Nat.card (S.C.prod V) =
      Nat.card S.C * Nat.card (S.Core.prod V)
    rw [card_prod S.C V, card_prod S.Core V, S.card_core, S.card_word]
    ring

end Probe

section Room

variable {M : Mission} {V A : Alphabet}

lemma turn_cancel {X Y : Alphabet} (e : Y ≃ X) :
    (turn e).trans (turn e.symm) = Port.refl X := by
  ext x y
  exact e.apply_symm_apply y

/-- Introduce enough spectators to host a drum on given bonus and grid
coordinates, plus room for passive synthesis letters. -/
lemma Sheet.extend (S : Sheet M) (amp : ℝ) (p : Port (V.prod S.grid) A) (spool : Alphabet) :
    ∃ (B : Alphabet) (q : Port A B) (a : Setup S V B),
      a.amp = amp ∧ a.input = p.trans q ∧ a.Room spool := by
  let link : Port (S.Z.prod (V.prod S.grid)) (S.Z.prod A) :=
    (.prod (.refl _) p)
  let zip := turn (X := S.Z.prod (V.prod S.grid)) (Y := S.Body V) (S.packV V).symm
  let mount := zip.trans link
  let B := (S.Z.prod A).prod spool
  let fore := Port.left (S.Z.prod A) spool
  let q := (Port.right _ _).trans fore
  refine ⟨B,q,⟨amp,mount.trans fore⟩,rfl,?_,
    .intro (.right ..) ((Port.apart _ _).pre_left mount)⟩
  let zip' := turn (Y := S.Z.prod (V.prod S.grid)) (X := S.Body V) (S.packV V)
  have e : zip'.trans zip = Port.refl _ := turn_cancel _
  have h : (Port.right _ _).trans link = p.trans (.right ..) := Port.right_prod ..
  change ((Port.right ..).trans ((zip'.trans zip).trans link)).trans fore = _
  rw [e, Port.refl_trans, h]
  rfl

lemma Sheet.straight_root (S : Sheet M) (V : Alphabet) [AddCommGroup V] (amp : ℝ) :
    letI := S.group V
    let D := (S.straight V amp).D
    let p := D.root.trans D.mount
    ∀ u v x, p.get (u-x) = p.get (v-x) ↔ p.get u = p.get v := by
  intro D p u v x
  let row (x : S.Body V) : Tile.Tier M.r S.c × V := (x.1.1,x.2)
  change row u - row x = row v - row x ↔ row u = row v
  rw [sub_left_inj]

end Room

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
