module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EigerLand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Driver

/-!
# Precision dials

Used to relax both ordinary and round probes. Each dial has a tag
perturbation and a scale (`mist`) controlling motion on land.
There is an actual dial `cap` and looser dials `soft m`. The
latter use the margin of the unary `nudge`, and the analogous
relaxation applied to the gnat itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape CategoryTheory
variable {R : Roster} {S : Shape R}

namespace Eiger
variable {A B : R.Alg}

structure Dial (S : Shape R) where
  tag {A : R.Alg} : R.Coord A → S.inputs A → S.inputs A
  mist {A : R.Alg} : R.Coord A → R.Coord A
  dvd {A : R.Alg} (t : R.Coord A) (e) (j) : mist t * mist t ∣ tag t e j
  tag_map {A B : R.Alg} (φ : A ⟶ B) t e :
    S.inputs.map φ (tag t e) = tag (R.line.map φ t) (S.inputs.map φ e)
  mist_map {A B : R.Alg} (φ : A ⟶ B) t : R.line.map φ (mist t) = mist (R.line.map φ t)
  tag_zero {A : R.Alg} (e : S.inputs A) : tag 0 e = 0
  mist_zero {A : R.Alg} : mist (0 : R.Coord A) = 0

namespace Dial
variable (D D' D'' : Dial S)

lemma allowed (t : R.Coord A) (e) : Allowed t (D.tag t e) :=
  fun φ h => by rw [tag_map, h, tag_zero]

/-- The two ratios. -/
structure Closer where
  s {A : R.Alg} : R.Coord A → R.Coord A
  r {A : R.Alg} : R.Coord A → R.Coord A
  tag_eq {A : R.Alg} (t : R.Coord A) e : D'.tag t (attenuate (s t) e) = D.tag t e
  mist_eq {A : R.Alg} (t : R.Coord A) : D'.mist t * r t = D.mist t
  s_map {A B : R.Alg} (φ : A ⟶ B) t : R.line.map φ (s t) = s (R.line.map φ t)
  r_map {A B : R.Alg} (φ : A ⟶ B) t : R.line.map φ (r t) = r (R.line.map φ t)
  s_zero {A : R.Alg} : s (0 : R.Coord A) = 0
  r_zero {A : R.Alg} : r (0 : R.Coord A) = 0

variable {D D' D''}

def Closer.trans (a : D.Closer D') (b : D'.Closer D'') : D.Closer D'' where
  s t := b.s t * a.s t
  r t := b.r t * a.r t
  tag_eq t e := by
    rw [← a.tag_eq, ← b.tag_eq]
    exact congrArg _ (funext fun _ => mul_assoc ..)
  mist_eq _ := by rw [← mul_assoc, b.mist_eq, a.mist_eq]
  s_map φ _ := by rw [← a.s_map, ← b.s_map]; exact map_mul (core.map R.p φ).hom _ _
  r_map φ _ := by rw [← a.r_map, ← b.r_map]; exact map_mul (core.map R.p φ).hom _ _
  s_zero := by intro; rw [a.s_zero, mul_zero]
  r_zero := by intro; rw [a.r_zero, mul_zero]

variable (T : Trait S) (N : Precision S) (f : Fan S)

def cap : Dial S where
  tag := T.adjust N
  mist := f.gnat
  dvd := f.gnat_sq_dvd_adjust T N
  tag_map := T.map_adjust N
  mist_map := f.gnat_map
  tag_zero := T.adjust_at_zero N
  mist_zero := f.gnat_zero

def wisp (m : ℕ) (t : R.Coord A) := R.relaxed m (f.gnat t) (some 1)

variable (m : ℕ)

lemma wisp_adjust (t : R.Coord A) :
    wisp f m t * R.margin m (f.gnat t) = f.gnat t := by
  simpa [wisp, Precision.power] using R.relaxed_mul m (f.gnat t) (some 1)

lemma wisp_sq (t : R.Coord A) (n) : wisp f m t * wisp f m t ∣ R.relaxed m t n := by
  cases n with
  | none => exact dvd_zero _
  | some n =>
    have h : (2:ℕ) ≤ R.p ^ f.g :=
      one_lt_pow₀ (Fact.out : R.p.Prime).one_lt (by unfold Fan.g; omega)
    have e : R.margin m t = R.margin m (f.gnat t) ^ R.p ^ f.g := by
      nth_rw 1 [← f.gnat_pow t]
      unfold Ground.margin; rw [map_pow]
    rw [← pow_two, Ground.relaxed, e, wisp, Ground.relaxed, ← pow_mul, ← pow_mul]
    apply pow_dvd_pow
    rw [PNat.one_coe, mul_one, mul_comm _ 2]
    exact Nat.mul_le_mul h (Nat.sub_le_sub_right (Nat.le_mul_of_pos_right _ n.pos) _)

def soft : Dial S where
  tag := T.nudge N m
  mist := wisp f m
  dvd t e j := by
    refine dvd_add ?_ (dvd_mul_of_dvd_left (wisp_sq ..) _)
    have h : wisp f m t ∣ f.gnat t := ⟨_, (wisp_adjust ..).symm⟩
    exact (mul_dvd_mul h h).trans (f.gnat_sq_dvd_input T t j)
  tag_map := T.map_nudge N m
  mist_map φ t := by erw [wisp, wisp, R.map_relaxed, f.gnat_map]
  tag_zero := T.nudge_at_zero N m
  mist_zero := by simp [wisp]

def shy : (cap T N f).Closer (soft T N f m) where
  s := R.margin m
  r t := R.margin m (f.gnat t)
  tag_eq := T.nudge_margin N m
  mist_eq := wisp_adjust f m
  s_map φ _ := R.map_margin m _ φ
  r_map _ _ := by rw [Ground.map_margin, Fan.gnat_map]
  s_zero := R.margin_zero m
  r_zero := by simp

def lessen : (soft T N f (m+1)).Closer (soft T N f m) where
  s := R.loss m
  r t := R.loss m (f.gnat t)
  tag_eq := T.nudge_loss N m
  mist_eq t := R.relaxed_mul_loss m (f.gnat t) (some 1)
  s_map φ _ := R.map_loss m _ φ
  r_map _ _ := by rw [Ground.map_loss, Fan.gnat_map]
  s_zero := R.loss_zero m
  r_zero := by simp

lemma closer {m n : ℕ} (h : m < n) : Nonempty ((soft T N f n).Closer (soft T N f m)) := by
  induction h with
  | refl => exact ⟨lessen ..⟩
  | step _ ih =>
    obtain ⟨b⟩ := ih
    exact ⟨(lessen ..).trans b⟩

/-! ## Precision change on animators -/
open Animator

variable (D)

abbrev Fit {l} (hl : 0 < l) (t : R.Coord A) (e : S.inputs A) (u : S.Animator l A) :=
  u.Okay hl (D.mist t) (D.tag t e)

lemma fit_map {l : ℕ∞} {hl : 0 < l} {t : R.Coord A} {e u}
    (φ : A ⟶ B) (h : D.Fit hl t e u) :
    D.Fit hl (R.line.map φ t) (S.inputs.map φ e) (Animator.map φ u) := by
  erw [Fit, ← tag_map, ← mist_map]
  exact h.map φ

lemma fit_at_zero {l : ℕ∞} (hl : 0 < l) (e : S.inputs A) (u) :
    D.Fit hl 0 e u ↔ u.a.Fits 0 := by
  rw [Fit, tag_zero, mist_zero]
  exact ⟨fun h => h.1, fun h => h.okay_zero ..⟩

variable {D}

namespace Closer
variable (a : D.Closer D') {l : ℕ∞}

def tune (t : R.Coord A) (e : S.inputs A) := attenuate (a.s t) e

def tweak (t : R.Coord A) (u : S.Animator l A) : S.Animator l A :=
  ⟨u.a, fun j => a.r t • u.x j, fun j => a.r t • u.r j⟩

lemma tune_map (φ : A ⟶ B) t e :
    S.inputs.map φ (a.tune t e) = a.tune (R.line.map φ t) (S.inputs.map φ e) := by
  erw [tune, tune, map_attenuate, s_map]

lemma tweak_map (φ : A ⟶ B) t (u : S.Animator l A) :
    Animator.map φ (a.tweak t u) = a.tweak (R.line.map φ t) (Animator.map φ u) := by
  erw [tweak, tweak, ← r_map]
  exact Animator.ext rfl
    (funext fun _ => Matrix.ext fun _ _ => map_mul (core.map R.p φ).hom _ _)
    (funext fun _ => funext fun _ => map_mul (core.map R.p φ).hom _ _)

lemma tune_zero (e : S.inputs A) : a.tune 0 e = 0 := by
  rw [tune, s_zero, zero_attenuate]

lemma tweak_zero (u : S.Animator l A) : a.tweak 0 u = u.a.still := by
  rw [tweak, r_zero]
  exact Animator.ext rfl (funext fun _ => zero_smul ..) (funext fun _ => zero_smul ..)

lemma tweak_mat (hl : 0 < l) (t : R.Coord A) (u : S.Animator l A) (j) :
    (a.tweak t u).mat hl (D'.mist t) j = u.mat hl (D.mist t) j := by
  simp only [Animator.mat, tweak, Splice.fix, smul_smul, mist_eq]

variable {hl : 0 < l} {t : R.Coord A} {e u}

lemma fit (h : D.Fit hl t e u) :
    D'.Fit hl t (a.tune t e) (a.tweak t u) := by
  rw [Fit, Okay, tune, tag_eq]
  exact ⟨h.1, fun j => by rw [tweak_mat]; exact h.2 j⟩

lemma driver_eq (h : D.Fit hl t e u) :
    driver (a.fit h) = driver h :=
  Driver.ext (funext fun _ => a.tweak_mat ..) (by
    simp only [driver, tweak, smul_smul, mist_eq])

end Closer
end Dial
end Eiger

/-! ## Level change -/

namespace Shape.Animator
variable {l m : ℕ∞} {A B : R.Alg}
variable (h : m ≤ l)

def descend (u : S.Animator l A) : S.Animator m A :=
  ⟨Actor.lower h u.a, u.x, u.r⟩

lemma descend_map (φ : A ⟶ B) (u : S.Animator l A) :
    descend h (map φ u) = map φ (descend h u) :=
  Animator.ext (Actor.lower_map ..) rfl rfl

lemma descend_one : descend h (1 : S.Animator l A) = 1 :=
  Animator.ext (map_one (Actor.lower h)) rfl rfl

lemma descend_still (a : S.Actor l A) :
    descend h a.still = (Actor.lower h a).still := rfl

variable (hm : 0 < m)

lemma descend_mat (u : S.Animator l A) (d) :
    (descend h u).mat hm d = u.mat (hm.trans_le h) d := by
  funext j
  simp only [mat, descend, Actor.lead_lower]

variable {u v w : S.Animator l A} {hl : 0 < l} {d : R.Coord A} {q}

lemma Okay.descend (hu : u.Okay hl d q) : (u.descend h).Okay hm d q :=
  ⟨hu.1.lower h, by rw [descend_mat]; exact hu.2⟩

lemma descend_driver (hu : u.Okay hl d q) : driver (hu.descend h hm) = driver hu :=
  Driver.ext (descend_mat ..) rfl

lemma Mul.descend (p : Mul hl d u v w) :
    Mul hm d (u.descend h) (v.descend h) (w.descend h) where
  a := by simp only [Animator.descend, p.a, map_mul]
  good j := by simp only [Animator.descend, Actor.lead_lower]; exact p.good j
  r j := by rw [descend_mat]; exact p.r j

end Shape.Animator
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
