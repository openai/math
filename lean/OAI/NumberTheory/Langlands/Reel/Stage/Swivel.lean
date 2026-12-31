module

public import OAI.NumberTheory.Langlands.Reel.Stage
public import OAI.NumberTheory.Langlands.Hub
public import OAI.ArithmeticGeometry.Langlands.Word.More

/-!
# Centering again on a congruence class

A fixed overhead in precision lets us rotate a stage to center
it at an individual Frobenius, compatibly with labels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel.Stage

open ArithmeticGeometry.Langlands
open Filter _root_.Matrix

variable {D : Hub} {n m : ℕ}

def Firm (l : ℕ) (A : Matrix (Fin n) (Fin n) (integers D.K)) : Prop :=
  Word.mk l A.det ≠ 0

variable {A : Matrix (Fin n) (Fin n) (integers D.K)} {l : ℕ}

lemma survives {x : integers D.K} (h : x ≠ 0) : ∀ᶠ k in atTop, Word.mk k x ≠ 0 := by
  have e : 0 < ‖(x : D.K)‖ := norm_pos_iff.mpr (fun hx => h (Subtype.ext hx))
  have p : (1 : ℝ) < D.ℓ.val := by exact_mod_cast D.ℓ.property.one_lt
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt p).inv_tendsto_atTop.eventually
    (eventually_lt_nhds e)] with k hk using fun he => hk.not_ge (Word.mk_eq_zero.mp he)

lemma exists_firm (h : A.det ≠ 0) : ∃ l, Firm l A := (survives h).exists

lemma Firm.back (h : Firm l A) :
    ∃ R : Matrix (Fin n) (Fin n) (integers D.K),
      R * A = (D.ℓ.val ^ l : ℕ) • (1 : Matrix (Fin n) (Fin n) (integers D.K)) ∧
      A * R = (D.ℓ.val ^ l : ℕ) • (1 : Matrix (Fin n) (Fin n) (integers D.K)) := by
  obtain ⟨c,hc⟩ : A.det ∣ (D.ℓ.val : integers D.K)^l :=
    (ValuationRing.dvd_total ..).resolve_right fun d => h (Word.mk_eq_zero_iff_dvd.mpr d)
  rw [← Nat.cast_smul_eq_nsmul (integers D.K),Nat.cast_pow,hc,mul_comm _ c,mul_smul]
  exact ⟨c • A.adjugate,by rw [Matrix.smul_mul,adjugate_mul],by rw [Matrix.mul_smul,mul_adjugate]⟩

lemma Firm.kill (h : Firm l A) {k} (X : Matrix (Fin n) (Fin m) (D.W k))
    (z : A.map (Word.mk k) * X = 0) : (D.ℓ.val ^ l : ℕ) • X = 0 := by
  obtain ⟨R,r,-⟩ := h.back
  have e : ((R * A).map (Word.mk k)) * X = 0 := by
    rw [Matrix.map_mul,Matrix.mul_assoc,z,Matrix.mul_zero]
  rwa [r,Matrix.map_smul _ _ (_root_.map_nsmul _ _),Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.smul_mul, Matrix.one_mul] at e

lemma Firm.cancel (h : Firm l A) {k}
    (X : Matrix (Fin n) (Fin m) (integers D.K))
    (z : (A * X).map (Word.mk (l+k)) = 0) : X.map (Word.mk k) = 0 := by
  rw [Matrix.map_mul] at z
  ext i j
  have e := congrFun (congrFun (h.kill _ z) i) j
  apply (Word.reduce_eq_zero_iff_pow_mul_eq_zero (Nat.le_add_left k l)
    (x := Word.mk (l+k) (X i j))).mpr
  simpa [nsmul_eq_mul] using e

lemma Firm.solve (h : Firm l A)
    (C : Matrix (Fin n) (Fin m) (integers D.K))
    (z : C.map (Word.mk (l+1)) = 0) :
    ∃ X : Matrix (Fin n) (Fin m) (integers D.K),
      A * X = C ∧ X.map (Word.mk 1) = 0 := by
  obtain ⟨R,-,r⟩ := h.back
  have d (i j) : (D.ℓ.val : integers D.K) ^ l ∣ C i j :=
    (pow_dvd_pow _ l.le_succ).trans
      (Word.mk_eq_zero_iff_dvd.mp (congrFun (congrFun z i) j))
  choose y ey using d
  let X := R * Matrix.of y
  have e : A * X = C := by
    unfold X
    rw [← Matrix.mul_assoc,r,Matrix.smul_mul,Matrix.one_mul]
    ext i j
    simp [nsmul_eq_mul,ey]
  exact ⟨X,e,h.cancel X (by rwa [e])⟩

abbrev Tail (D : Hub) (n m : ℕ) := Matrix (Fin n) (Fin m) (integers D.K)

variable {G : Type} [Group G] (b : Stage (integers D.K) G n m)

def turn (g : G) (X : Tail D n m) := b.V g * X + b.C g

variable {b} {u : G}

lemma Centered.C_one (h : b.Centered u) : b.C 1 = 0 := by
  simpa using (h.cocycle 1 1).symm

lemma Centered.turn_one (h : b.Centered u) (X) : b.turn 1 X = X := by
  simp [turn,h.C_one]

lemma Centered.turn_mul (h : b.Centered u) (g g' X) :
    b.turn (g*g') X = b.turn g (b.turn g' X) := by
  simp [turn,h.cocycle,Matrix.mul_add,Matrix.mul_assoc,add_assoc]

structure Spin (b : Stage (integers D.K) G n m) (l : ℕ) (f : G) (X : Tail D n m) :
    Prop where
  firm : Firm l (1 - b.V f)
  fixed : b.turn f X = X
  zero : X.map (Word.mk 1) = 0

def Same (b : Stage (integers D.K) G n m) (k : ℕ) (g g' : G) : Prop :=
  (b.V g).map (Word.mk k) = (b.V g').map (Word.mk k) ∧
  (b.C g).map (Word.mk k) = (b.C g').map (Word.mk k)

lemma Centered.spin {f} (h : b.Centered u) (t : Firm l (1 - b.V u))
    (r : b.Same (l+1) f u) : ∃ X, b.Spin l f X := by
  have V : (b.V f).map (Word.mk l) = (b.V u).map (Word.mk l) :=
    congrArg (fun x => x.map (Word.reduce l.le_succ)) r.1
  have s : Firm l (1 - b.V f) := by
    have e : (1 - b.V f).map (Word.mk l) = (1 - b.V u).map (Word.mk l) := by
      simp only [Matrix.map_sub (Word.mk _) (_root_.map_sub _),V]
    unfold Firm at *
    rw [RingHom.map_det] at t ⊢
    exact fun eq => t ((congrArg Matrix.det e.symm).trans eq)
  obtain ⟨X,x,z⟩ := s.solve (b.C f) (by rw [r.2,h.center,Matrix.map_zero _ (map_zero _)])
  exact ⟨X,s,by rw [turn,← x,Matrix.sub_mul,Matrix.one_mul]; abel,z⟩

lemma map_turn (b : Stage (integers D.K) G n m) (k g X) :
    (b.turn g X).map (Word.mk k) =
      (b.V g).map (Word.mk k) * X.map (Word.mk k) + (b.C g).map (Word.mk k) := by
  rw [turn,Matrix.map_add _ (map_add _),Matrix.map_mul]

variable {f : G} {X : Tail D n m} {k : ℕ}

lemma Spin.digit (s : b.Spin l f X) (g) :
    (b.turn g X).map (Word.mk 1) = (b.C g).map (Word.mk 1) := by
  rw [map_turn,s.zero,Matrix.mul_zero,zero_add]

lemma Spin.center (s : b.Spin l f X) (h : b.Centered u) {g}
    (r : b.Same (l+k) (f*g) (g*f)) :
    (b.turn g X).map (Word.mk k) = X.map (Word.mk k) := by
  let Y := b.turn g X
  have a : (b.turn f Y).map (Word.mk (l+k)) = Y.map (Word.mk (l+k)) := by
    unfold Y
    rw [← h.turn_mul,map_turn,r.1,r.2,← map_turn,h.turn_mul,s.fixed]
  have e : (1 - b.V f) * (Y - X) = Y - b.turn f Y := by
    have c : b.C f = X - b.V f * X := (eq_sub_iff_add_eq').mpr s.fixed
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,turn,c]
    abel
  rw [← sub_eq_zero, ← Matrix.map_sub _ (map_sub _)]
  exact s.firm.cancel _ (by rw [e,Matrix.map_sub _ (map_sub _),a,sub_self])

abbrev Wing (D : Hub) (n m k : ℕ) := Matrix (Fin n) (Fin m) (D.W k)

lemma Spin.wing (s : b.Spin l f X) (h : b.Centered u)
    {L : Type} [Group L] (φ : G →* L)
    (r : ∀ g g', φ g = φ g' → b.Same (l+k) g g') :
    ∃ w : L → Wing D n m k, ∀ g, w (φ g * φ f * (φ g)⁻¹) = (b.turn g X).map (Word.mk k) := by
  classical
  let q g := φ g * φ f * (φ g)⁻¹
  let d := Function.invFun q
  refine ⟨fun a => (b.turn (d a) X).map (Word.mk k),fun g => ?_⟩
  let t := d (q g)
  let v := t⁻¹*g
  have e : φ t * φ f * (φ t)⁻¹ = φ g * φ f * (φ g)⁻¹ :=
    Function.invFun_eq (f := q) ⟨g,rfl⟩
  have a : φ (f*v) = φ (v*f) := by
    simp only [v,map_mul,map_inv]
    calc
      _ = (φ t)⁻¹ * (φ t * φ f * (φ t)⁻¹) * φ g := by group
      _ = _ := by rw [e]; group
  calc
    (b.turn t X).map (Word.mk k) = (b.turn (t*v) X).map (Word.mk k) := by
      rw [h.turn_mul,map_turn,map_turn b k t,s.center h (r _ _ a)]
    _ = _ := by rw [show t*v = g by unfold v; group]

end OAI.NumberTheory.Langlands.Reel.Stage
