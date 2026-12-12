module

public import OAI.NumberTheory.Transcendence.Deep.TrayEff.Axiomatize
public import OAI.NumberTheory.Transcendence.Deep.TrayEff.Raw
public import OAI.NumberTheory.Transcendence.Deep.TrayEff.API

/-!
# Compile the Horn laws for a universal tray

Two sorts, for the tray and its monoid. Encode labels for operations
and relations using sums & products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.UnivTray

open Tray Horn

abbrev Label (R : Type) (P : PLRing.{0,0}) :=
  (ℕ × ℕ × ℕ) ⊕ (R ⊕ P.A) ⊕ ℤ ⊕ P.M ⊕ (P.M × P.M)

abbrev Str (R : Type) (P : PLRing.{0,0}) := Structure Bool (Label R P)

section
variable {R : Type} {P : PLRing.{0,0}}

local notation "tag[" n "," i "," j "]" => Sum.inl (n, i, j)
local notation "tag[" n "," i "]" => Sum.inl (n, i, 0)
local notation "tag[" n "]" => Sum.inl (n, 0, 0)

@[implicit_reducible] def decode (S : Str R P) : Raw R P where
  A := S.X false
  M := S.X true
  zero := ⟨S.z false⟩
  mone := ⟨S.z true⟩
  one := ⟨S.op false false tag[0] (S.z false) (S.z false)⟩
  add := ⟨S.op false false tag[1]⟩
  mul := ⟨S.op false false tag[2]⟩
  neg := ⟨fun a => S.op false false tag[3] a (S.z false)⟩
  mmul := ⟨S.op true true tag[4]⟩
  sign a := S.op false false tag[5] a (S.z false)
  d a := S.op false false tag[6] a (S.z false)
  pd n a := S.op false false tag[7,n] a (S.z false)
  α m := S.op true false tag[8] m (S.z true)
  dlog m := S.op true false tag[9] m (S.z true)
  proj a := S.op false false tag[10] a (S.z false)
  inv a := S.op false false tag[11] a (S.z false)
  logunit a := S.op false true tag[12] a (S.z false)
  nat n := S.op false false tag[13,n] (S.z false) (S.z false)
  pow a n := S.op false false tag[14,n] a (S.z false)
  conv n k := S.op false false tag[15,n,k]
  scal r := S.op false false (.inr (.inl (.inl r))) (S.z false) (S.z false)
  x a := S.op false false (.inr (.inl (.inr a))) (S.z false) (S.z false)
  m p := S.op true true (.inr (.inr (.inr (.inl p)))) (S.z true) (S.z true)
  jump p q := S.op true true (.inr (.inr (.inr (.inr (p,q))))) (S.z true) (S.z true)
  F i a := S.rel false tag[16,i] a (S.z false)
  deg i a := S.rel false (.inr (.inr (.inl i))) a (S.z false)

def encode (X : Raw R P) : Str R P where
  X
    | false => X.A
    | true => X.M
  z
    | false => (0 : X.A)
    | true => (1 : X.M)
  op
    | false, false => fun l (a b : X.A) =>
      match l with
      | .inl (k, n, j) =>
        match k with
        | 0 => (1 : X.A)
        | 1 => a + b
        | 2 => a * b
        | 3 => -a
        | 5 => X.sign a
        | 6 => X.d a
        | 7 => X.pd n a
        | 10 => X.proj a
        | 11 => X.inv a
        | 13 => X.nat n
        | 14 => X.pow a n
        | _ => X.conv n j a b
      | .inr (.inl (.inl r)) => X.scal r
      | .inr (.inl (.inr x)) => X.x x
      | _ => a
    | true, true => fun l (m n : X.M) =>
      match l with
      | .inr (.inr (.inr (.inl p))) => X.m p
      | .inr (.inr (.inr (.inr (p,q)))) => X.jump p q
      | _ => m * n
    | false, true => fun _ a _ => X.logunit a
    | true, false => fun l m _ =>
      match l with
      | .inl (8, _, _) => X.α m
      | _ => X.dlog m
  rel
    | false => fun l a _ =>
      match l with
      | .inl (_, n, _) => X.F n a
      | .inr (.inr (.inl i)) => X.deg i a
      | _ => True
    | true => fun _ _ _ => True

lemma decode_encode (X : Raw R P) : decode (encode X) = X := rfl

def decodeHom {S T : Str R P} (φ : S.Hom T) : (decode S).Hom (decode T) where
  g := φ.f false
  h := φ.f true
  zero := φ.map_z false
  mone := φ.map_z true
  add := φ.map_op _ _ _
  mul := φ.map_op _ _ _
  mmul := φ.map_op _ _ _
  one := by
    have h := φ.map_op false false tag[0] (S.z false) (S.z false)
    rw [φ.map_z] at h
    exact h
  sign _ := by dsimp only [decode]; rw [φ.map_op, φ.map_z]
  d _ := by dsimp only [decode]; rw [φ.map_op, φ.map_z]
  pd _ _ := by dsimp only [decode]; rw [φ.map_op, φ.map_z]
  α _ := by dsimp only [decode]; rw [φ.map_op, φ.map_z]
  dlog _ := by dsimp only [decode]; rw [φ.map_op, φ.map_z]
  scal _ := by dsimp only [decode]; rw [φ.map_op, φ.map_z]
  x _ := by dsimp only [decode]; rw [φ.map_op, φ.map_z]
  m _ := by dsimp only [decode]; rw [φ.map_op, φ.map_z]
  F h := by dsimp only [decode]; rw [← φ.map_z]; exact φ.map_rel _ _ _ _ h
  deg h := by dsimp only [decode]; rw [← φ.map_z]; exact φ.map_rel _ _ _ _ h

lemma decode_zero (S : Str R P) : (0 : (decode S).A) = S.z false := rfl
lemma decode_one (S : Str R P) :
    (1 : (decode S).A) = S.op false false tag[0] (S.z false) (S.z false) := rfl
lemma decode_add (S : Str R P) (x y : (decode S).A) :
    x + y = S.op false false tag[1] x y := rfl
lemma decode_mul (S : Str R P) (x y : (decode S).A) :
    x * y = S.op false false tag[2] x y := rfl
lemma decode_neg (S : Str R P) (x : (decode S).A) :
    -x = S.op false false tag[3] x (S.z false) := rfl
lemma decode_mone (S : Str R P) : (1 : (decode S).M) = S.z true := rfl
lemma decode_mmul (S : Str R P) (x y : (decode S).M) :
    x * y = S.op true true tag[4] x y := rfl

end

/-! ## Axiomatize -/

lemma ring :
    Can (ALL (R : Type) (P : PLRing.{0,0}) [ERep R] [ERep P.A] [ERep P.M],
      alphabet Bool (Label R P) ⟶ₑ
      axiomatize (fun S : Str R P => (decode S).IsRing)) := by
  simp only [Raw.isRing_iff]
  dsimp only [decode_zero, decode_one, decode_add, decode_mul, decode_neg]
  dsimp only [decode]
  eff

@[local effect] lemma eff_even : Eff (Even : ℤ → Prop) := by
  eff_intro x
  rw [Int.even_iff]
  eff

@[local effect] lemma eff_odd : Eff (Odd : ℤ → Prop) := by
  eff_intro x
  rw [← Int.not_even_iff_odd]
  eff

@[local effect] lemma eff_bell : Eff Nat.uniformBell := by
  eff_intro m n
  eff_cases h : n = 0
  · eff
  · rw [h, Nat.uniformBell_zero_right]
    eff
  · rw [Nat.uniformBell_eq_div _ h]
    eff

lemma dg :
    Can (ALL (R : Type) (P : PLRing.{0,0}) [ERep R] [ERep P.A] [ERep P.M],
      alphabet Bool (Label R P) ⟶ₑ
      axiomatize (fun S : Str R P => (decode S).IsDG)) := by
  simp only [Raw.isDG_iff]
  dsimp only [decode_zero, decode_one, decode_add, decode_mul, decode_neg]
  dsimp only [decode]
  eff

lemma pd :
    Can (ALL (R : Type) (P : PLRing.{0,0}) [ERep R] [ERep P.A] [ERep P.M],
      alphabet Bool (Label R P) ⟶ₑ
      axiomatize (fun S : Str R P => (decode S).IsPD)) := by
  simp only [Raw.isPD_iff]
  dsimp only [decode_zero, decode_one, decode_add, decode_mul]
  dsimp only [decode]
  eff

lemma filt :
    Can (ALL (R : Type) (P : PLRing.{0,0}) [ERep R] [ERep P.A] [ERep P.M],
      alphabet Bool (Label R P) ⟶ₑ
      axiomatize (fun S : Str R P => (decode S).IsFiltered)) := by
  simp only [Raw.isFiltered_iff]
  dsimp only [decode_zero, decode_one, decode_add, decode_mul, decode_neg]
  dsimp only [decode]
  eff

lemma log :
    Can (ALL (R : Type) (P : PLRing.{0,0}) [ERep R] [ERep P.A] [ERep P.M],
      alphabet Bool (Label R P) ⟶ₑ
      axiomatize (fun S : Str R P => (decode S).IsLog)) := by
  simp only [Raw.isLog_iff]
  dsimp only [decode_zero, decode_one, decode_add, decode_mul, decode_mone, decode_mmul]
  dsimp only [decode]
  eff

lemma under :
    Can (ALL (R : Type) [CommRing R] (P : PLRing.{0,0}) [ERep R] [ERep P.A] [ERep P.M],
      alphabet Bool (Label R P) ⟶ₑ enumRing R ⟶ₑ plData P ⟶ₑ
      INPUT g : R → P.A, axiomatize (fun S : Str R P => (decode S).IsUnder g)) := by
  simp only [Raw.isUnder_iff]
  dsimp only [decode_zero, decode_one, decode_add, decode_mul, decode_neg, decode_mmul]
  dsimp only [decode]
  eff

lemma weakInitial_model :
    Can (ALL (R : Type) [CommRing R] [ERep R]
        (P : PLRing.{0,0}) [ERep P.A] [ERep P.M]
        (L : ℕ∞) (f : (basic R).res.Hom P),
      uData L f ⟶ₑ INPUT flag,
      weakInitial (fun S : Str R P => (decode S).Model L f flag)) := by
  eff_intro' R P L f flag
  eff_have : alphabet Bool (Label R P)
  · eff
  eff_apply weakInitial_of_axiomatize
  · eff
  simp only [Raw.model_iff]
  eff_apply axiomatize_and
  · eff_apply ring; eff
  eff_apply axiomatize_and
  · eff_apply dg; eff
  eff_apply axiomatize_and
  · eff_apply filt; eff
  eff_apply axiomatize_and
  · eff_apply pd; eff
  eff_apply axiomatize_and
  · eff_apply log; eff
  eff_apply axiomatize_and
  · eff_apply under <;> eff
  dsimp only [decode_zero]
  dsimp only [decode]
  eff

/-! ## Data -/

def primary (T : Tray) [ERep T] [ERep T.log.M] : ETask :=
  trayFrameData T ∧ₑ
    (mulOps T.log.M ∧ₑ enumerate T.log.M ∧ₑ semiEqE T.log.M) ∧ₑ
    getE ⇑T.log.α ∧ₑ getE T.dlog ∧ₑ pdTask T

lemma unit :
    Can (ALL (T : Tray) [ERep T] [ERep T.log.M], primary T ⟶ₑ unitTask T) := by
  eff_intro' T u
  eff_obtain m hm := can_search _ _ (T.isLog u).exists
  · eff
  · eff
  eff_via m
  · eff
  · exact (T.isLog u).unique hm (by simp)

lemma twist :
    Can (ALL (T : Tray) [ERep T] [ERep T.log.M], primary T ⟶ₑ getE T.twist) := by
  eff_intro' T δ
  eff_obtain m hm := can_search _ _ (show ∃ m, T.log.α m = 1 + δ from ⟨_, T.α_twist δ⟩)
  · eff
  · eff
  eff_via m
  · eff
  · exact T.eq_twist hm

lemma enumJ :
    Can (ALL (T : Tray) [ERep T], trayFrameData T ⟶ₑ enumerate T.J) := by
  eff_intro' T
  eff_change enumerate {x : T.deg0 // x.val ∈ T.F 1}
  eff

lemma ratio :
    Can (ALL (T : Tray) [ERep T] [ERep T.log.M], primary T ⟶ₑ ratioTask T) := by
  eff_intro' T m n h
  eff_obtain δ k := can_search _ _ (T.red_eq_iff_twist.mp h)
  · eff [enumJ]
  · eff [twist]
  eff_via δ
  · eff
  · exact ((T.ratio_eq_iff h _).mpr k).symm

lemma red :
    Can (ALL (T : Tray) [ERep T] [ERep T.log.M], primary T ⟶ₑ
      INPUT m n, semi (T.redM m = T.redM n)) := by
  eff_intro' T m n
  rw [T.red_eq_iff_twist]
  eff [enumJ, twist]

lemma inv :
    Can (ALL (T : Tray) [ERep T], trayFrameData T ⟶ₑ getE T.invOneAdd) := by
  eff_intro' T δ
  eff_obtain x hx := can_search _ (fun x : T.deg0 => (1 + (δ : T.deg0)) * x = 1)
    ⟨_, T.one_add_mul_inv δ⟩
  · eff
  · eff
  eff_via x
  · eff
  · exact (T.unitOK δ.property).mul_right_inj.mp (hx.trans (T.one_add_mul_inv δ).symm)

lemma ops :
    Can (ALL (T : Tray) [ERep T] [ERep T.log.M], primary T ⟶ₑ trayOps T) := by
  eff [unit, ratio, inv]

section
variable {R : Type} {P : PLRing.{0,0}}

def Raw.alg (X : Raw R P) [ERep X.A] : ETask :=
  (((ringOps X.A ∧ₑ semiEqE X.A ∧ₑ enumerate X.A) ∧ₑ getE X.sign ∧ₑ
    (INPUT i a, semi (X.deg i a))) ∧ₑ getE X.d) ∧ₑ
    (INPUT i a, semi (X.F i a))

def Raw.data [ERep R] [ERep P.A] [ERep P.M] (X : Raw R P) [ERep X.A] [ERep X.M] : ETask :=
  X.alg ∧ₑ
    (mulOps X.M ∧ₑ enumerate X.M ∧ₑ semiEqE X.M) ∧ₑ
    getE X.α ∧ₑ getE X.dlog ∧ₑ getE X.pd ∧ₑ
    getE X.scal ∧ₑ getE X.x ∧ₑ getE X.m

end

lemma data_decode :
    Can (ALL (R : Type) (P : PLRing.{0,0}) [ERep R] [ERep P.A] [ERep P.M]
        (S : Str R P) [e : ∀ i, ERep (S.X i)],
      S.data ⟶ₑ @Raw.data _ _ _ _ _ (decode S) (e false) (e true)) := by
  dsimp only [Raw.data, Raw.alg, ringOps, semiringOps, mulOps, addOps]
  dsimp only [decode_zero, decode_one, decode_add, decode_mul, decode_neg, decode_mone, decode_mmul]
  dsimp only [decode]
  eff (full)

section
variable {R : Type} [CommRing R] {P : PLRing.{0,0}} {f : (basic R).res.Hom P}

def tests (T : Tray) [ERep T] [ERep T.log.M] : ETask :=
  (semiEqE T ∧ₑ semiEqE T.log.M) ∧ₑ
  (INPUT i a, semi (a ∈ T.deg i)) ∧ₑ
  (INPUT i a, semi (a ∈ T.F i)) ∧ₑ
  (INPUT m n, semi (T.redM m = T.redM n))

structure Weak (L : ℕ∞) (flag : Bool) {T : Tray.{0}} (d : UData f T) : Prop where
  level : T.At L
  bot : flag = true → T.J = ⊥
  maps : ∀ (T' : Tray.{0}) (d' : UData f T'), T'.At L → (flag = true → T'.J = ⊥) →
    ∃ φ, d.map φ = d'

def payload [ERep R] [ERep P.A] [ERep P.M] {T : Tray} (d : UData f T)
    [ERep T] [ERep T.log.M] : ETask :=
  evalOps d ∧ₑ tests T

end

lemma payload_model :
    Can (ALL (R : Type) [CommRing R] [ERep R] (P : PLRing.{0,0}) [ERep P.A] [ERep P.M]
        (L : ℕ∞) (flag : Bool) (f : (basic R).res.Hom P)
        (X : Raw R P) [a : ERep X.A] [m : ERep X.M] (s : X.Model L f flag),
      X.data ⟶ₑ @payload _ _ _ _ _ _ _ _ s.data a m) := by
  eff_intro' R P L flag f X s
  let : ERep s.tray := inferInstanceAs (ERep X.A)
  let : ERep s.tray.log.M := inferInstanceAs (ERep X.M)
  eff_have : primary s.tray
  · eff_change X.alg ∧ₑ
      (mulOps X.M ∧ₑ enumerate X.M ∧ₑ semiEqE X.M) ∧ₑ
      getE X.α ∧ₑ getE X.dlog ∧ₑ pdTask s.tray
    eff_have : pdTask s.tray
    · eff_intro n (x,h) hx
      eff_change getE (x.val : X.A) at h
      eff_change @getE X.A (inferInstanceAs (ERep X.A)) (s.γ n x).val
      rw [s.val_γ n hx]
      eff
    eff
  eff_change (trayOps s.tray ∧ₑ getE X.scal ∧ₑ getE X.x ∧ₑ getE X.m) ∧ₑ tests s.tray
  eff [ops, red]

/-- Effective weakly universal tray, with semidecision of the atomic
tests and the operations required by the Church encoding. -/
theorem weak :
    Can (ALL (R : Type) [CommRing R] [ERep R]
        (P : PLRing.{0,0}) [ERep P.A] [ERep P.M]
        (L : ℕ∞) (f : (basic R).res.Hom P),
      uData L f ⟶ₑ INPUT flag,
      SOME (T : Tray.{0}) (d : UData f T) (a : ERep T) (m : ERep T.log.M),
        ensureE (Weak L flag d) (@payload _ _ _ _ _ _ _ _ d a m)) := by
  eff_intro' R P L f flag
  eff_obtain S h e := weakInitial_model R P L f flag
  · eff
  · eff
  eff_use h.1.tray
  eff_use h.1.data
  eff_use e false
  eff_use e true
  eff_split
  · eff_apply payload_model R P L flag f (decode S) (@ := e false) (@ := e true) h.1
    eff_apply data_decode R P S (@ := e)
    eff
  · refine ⟨h.1.atLevel, h.1.botJ, fun T d l j => ?_⟩
    obtain ⟨φ⟩ := h.2 (encode (Raw.Expand.raw d)) (Raw.Expand.model d l j)
    exact ⟨_, Raw.Expand.data d h.1 (decodeHom φ)⟩

end OAI.NumberTheory.Transcendence.Effective.UnivTray
