module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flex
public import OAI.NumberTheory.Langlands.AG.Power

/-!
# A margin for perturbations

This stronger activation condition gives room to refine models. It
asks for lifts of reframings in the perturbed parameters, specializing
correctly (to the ordinary special action) when the perturbation
coordinates vanish.

The exponent for perturbations has a margin `1/p^(m+1)`. It can be lost,
strictly, so as to kill the old perturbation coordinates on special
fibres. Any **finite** number of such losses can be taken.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG Shape

namespace Ground

variable (G : Ground) {A B : G.Alg}

/-- Margin factor, exponent `1/p^(m+1)`. -/
def margin (m : ℕ) (t : G.Coord A) := pfrobPow _ G.p (- (m+1 : ℤ)) t

lemma map_margin (m : ℕ) (t : G.Coord A) (f : A ⟶ B) :
    G.line.map f (G.margin m t) = G.margin m (G.line.map f t) :=
  map_pfrobPow _ _ (core.map G.p f).hom.toRingHom _

@[simp] lemma margin_zero (m) : G.margin m (0 : G.Coord A) = 0 := map_zero _

lemma margin_succ (m) (t : G.Coord A) :
    G.margin (m+1) t ^ G.p = G.margin m t := by
  unfold margin
  rw [← pfrob_apply, ← pfrobPow_succ]
  congr 2

lemma margin_pow (m) (t : G.Coord A) : G.margin m t ^ G.p ^ (m+1) = t := by
  induction m with
  | zero =>
    rw [margin, zero_add,pow_one, ← pfrob_apply, ← pfrobPow_succ]
    norm_num
  | succ _ ih =>
    rw [pow_succ', pow_mul, margin_succ, ih]

/-- Perturbation factor with margin. -/
def relaxed (m : ℕ) (t : G.Coord A) : Option ℕ+ → G.Coord A
  | none => 0
  | some n => G.margin m t ^ (G.p ^ (m+1) * n - 1)

private lemma bound (m) (n : ℕ+) : 1 < G.p ^ (m+1) * (n : ℕ) :=
  (one_lt_pow₀ (Fact.out : G.p.Prime).one_lt (Nat.succ_ne_zero _)).trans_le
    (Nat.le_mul_of_pos_right _ n.pos)

lemma relaxed_mul (m) (t : G.Coord A) (n) :
    G.relaxed m t n * G.margin m t = Precision.power t n := by
  cases n with
  | none => exact zero_mul _
  | some n =>
    rw [relaxed, ← pow_succ, Nat.sub_add_cancel (G.bound m n).le, pow_mul, margin_pow]
    rfl

lemma map_relaxed (m) (t : G.Coord A) (f : A ⟶ B) (n) :
    G.line.map f (G.relaxed m t n) = G.relaxed m (G.line.map f t) n := by
  cases n with
  | none => exact map_zero (core.map G.p f).hom
  | some n =>
    erw [relaxed, relaxed, ← map_margin]
    exact map_pow (core.map G.p f).hom _ _

@[simp] lemma relaxed_zero (m) (n) : G.relaxed m (0 : G.Coord A) n = 0 := by
  cases n with
  | none => rfl
  | some n =>
    rw [relaxed, margin_zero, zero_pow (Nat.sub_pos_of_lt (G.bound m n)).ne']

def loss (m) (t : G.Coord A) := G.margin (m+1) t ^ (G.p - 1)

lemma map_loss (m) (t : G.Coord A) (f : A ⟶ B) :
    G.line.map f (G.loss m t) = G.loss m (G.line.map f t) := by
  erw [loss,loss,← map_margin]
  exact map_pow (core.map G.p f).hom _ _

@[simp] lemma loss_zero (m) : G.loss m (0 : G.Coord A) = 0 :=
  by rw [loss, margin_zero, zero_pow (Nat.sub_pos_of_lt (Fact.out : G.p.Prime).one_lt).ne']

lemma relaxed_mul_loss (m) (t : G.Coord A) (n) :
    G.relaxed m t n * G.loss m t = G.relaxed (m+1) t n := by
  cases n with
  | none => exact zero_mul _
  | some n =>
    rw [relaxed, loss, relaxed, ← G.margin_succ m, ← pow_mul, ← pow_add,
      Nat.mul_sub, mul_one, pow_succ' _ (m+1), mul_assoc]
    congr 1
    have := Nat.mul_le_mul_left G.p (G.bound m n).le
    rw [mul_one] at this
    have := (Fact.out : G.p.Prime).one_lt
    omega

end Ground

variable {R : Roster} {S : Shape R} {O : Layer S} {A B : R.Alg}

namespace Shape

def attenuate (s : R.Coord A) (e : S.inputs A) : S.inputs A := fun i => s * e i

lemma map_attenuate (f : A ⟶ B) (s : R.Coord A) (e : S.inputs A) :
    S.inputs.map f (attenuate s e) = attenuate (R.line.map f s) (S.inputs.map f e) :=
  funext fun _ => map_mul (core.map R.p f).hom _ _

@[simp] lemma zero_attenuate (e : S.inputs A) :
    attenuate (0 : R.Coord A) e = 0 := funext fun _ => zero_mul _

end Shape

namespace Trait

variable (T : Trait S) (N : Precision S) (m : ℕ)

/-- Parameter perturbation with margin. -/
def nudge (t : R.Coord A) (e : S.inputs A) : S.inputs A :=
  fun i => T.input.app t i + R.relaxed m t (N i) * e i

@[simp] lemma nudge_zero (t : R.Coord A) :
    T.nudge N m t 0 = T.input.app t :=
  funext fun _ => by change _ + _ * 0 = _; rw [mul_zero,add_zero]

@[simp] lemma nudge_at_zero (e : S.inputs A) :
    T.nudge N m 0 e = 0 :=
  funext fun i => by
    change T.input.app (0 : R.Coord A) i + R.relaxed m 0 (N i) * e i = _
    rw [Ground.relaxed_zero,zero_mul,add_zero]
    exact congrFun T.input_zero i

lemma map_nudge (f : A ⟶ B) (t : R.Coord A) (e : S.inputs A) :
    S.inputs.map f (T.nudge N m t e) = T.nudge N m (R.line.map f t) (S.inputs.map f e) := by
  funext i
  unfold nudge
  erw [← Ground.map_relaxed, T.input.naturality]
  exact (map_add (core.map R.p f).hom _ _).trans
    (congrArg (_ + ·) (map_mul (core.map R.p f).hom _ _))

lemma allowed_nudge (t : R.Coord A) (e : S.inputs A) :
    Allowed t (T.nudge N m t e) :=
  fun f h => by rw [map_nudge,h,nudge_at_zero]

lemma nudge_margin (t : R.Coord A) (e : S.inputs A) :
    T.nudge N m t (attenuate (R.margin m t) e) = T.adjust N t e := by
  funext i
  unfold nudge attenuate
  rw [← mul_assoc, Ground.relaxed_mul]
  rfl

lemma nudge_loss (t : R.Coord A) (e : S.inputs A) :
    T.nudge N m t (attenuate (R.loss m t) e) = T.nudge N (m+1) t e := by
  funext i
  unfold nudge attenuate
  rw [← mul_assoc, Ground.relaxed_mul_loss]

end Trait


namespace Model

variable {T : Trait S} (M : Model O T) (N : Precision S)

set_option backward.isDefEq.respectTransparency.types false in
structure Slack (m : ℕ) where
  lift {A : _} (x : M.space A) (e : S.inputs A) (a : S.Actor O.level A)
    (h : a.Fits (T.nudge N m (M.flexBase.app x) e)) : M.space A
  over {A : _} (x : M.space A) e a h :
    M.map.app (lift x e a h) =
      O.lift _ a (M.map.app x) h (T.allowed_nudge _ _ _ _)
  natural {A B : _} (f : A ⟶ B) x e a h :
    M.space.map f (lift x e a h) =
      lift (M.space.map f x) (S.inputs.map f e) (Actor.map f a)
        (by rw [M.flexBase.naturality, ← T.map_nudge]; exact h.map f)
  specialize {A : _} (x : M.space A) e a h (hx : M.flexBase.app x = (0 : R.Coord A)) :
    lift x e a h = M.act.act a x (by
      rw [M.input_eq, hx, T.input_zero]
      rwa [hx, T.nudge_at_zero] at h)

def Loose : Prop := ∃ m, Nonempty (M.Slack N m)

variable {M N} {m : ℕ} (s : M.Slack N m)

namespace Slack

lemma congr {x : M.space A} {e e' : S.inputs A} {a h h'} (he : e = e') :
    s.lift x e a h = s.lift x e' a h' := by cases he; rfl

set_option backward.isDefEq.respectTransparency.types false in
def step : M.Slack N (m+1) where
  lift x e a h := s.lift x (attenuate (R.loss m _) e) a (by rwa [T.nudge_loss])
  over _ _ _ _ := (s.over ..).trans (O.lift_congr (T.nudge_loss ..) rfl rfl)
  natural _ _ _ _ _ := (s.natural ..).trans (s.congr (by
    rw [map_attenuate, Ground.map_loss, M.flexBase.naturality]))
  specialize _ _ _ _ hx := s.specialize _ _ _ _ hx

set_option backward.isDefEq.respectTransparency.types false in
def toFlex : M.FlexLift N where
  lift x e a h := s.lift x (attenuate (R.margin m _) e) a (by rwa [T.nudge_margin])
  over _ _ _ _ := (s.over ..).trans (O.lift_congr (T.nudge_margin ..) rfl rfl)
  natural _ _ _ _ _ := (s.natural ..).trans (s.congr (by
    rw [map_attenuate, Ground.map_margin, M.flexBase.naturality]))
  special _ _ _ _ hx := s.specialize _ _ _ _ hx

end Slack

lemma Loose.eventually (h : M.Loose N) : ∃ m, ∀ n ≥ m, Nonempty (M.Slack N n) := by
  obtain ⟨m,h⟩ := h
  refine ⟨m,fun n hn => ?_⟩
  induction hn with
  | refl => exact h
  | step _ ih => exact ih.map Slack.step

lemma Loose.flex (h : M.Loose N) : M.Flex N := by
  obtain ⟨_,⟨s⟩⟩ := h
  exact ⟨s.toFlex⟩

variable (M)

lemma loose_exact : M.Loose (.exactOnly S) := by
  have q {A} (x : M.space A) (e : S.inputs A) :
      T.nudge (.exactOnly S) 0 (M.flexBase.app x) e = M.input.app x := by
    rw [M.input_eq]; funext i
    change _ + 0 * e i = _
    rw [zero_mul,add_zero]
  exact ⟨0,⟨{
    lift x _ a h := M.act.act a x (by rwa [q] at h)
    over x e a h := (M.equivariant.act ..).trans (O.lift_congr
      ((M.input_eq x).symm.trans (q x e).symm) rfl rfl)
    natural _ _ _ _ _ := M.act.map_act ..
    specialize _ _ _ _ _ := rfl
  }⟩⟩

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
