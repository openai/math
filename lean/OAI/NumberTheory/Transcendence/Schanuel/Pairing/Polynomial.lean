module

public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Cost
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Arithmetic gates in pairing

`Usable`: admissibility predicate for unary arithmetic activations, polynomial
families of inexpensive adelic height and limited bandwidth. Stable under the local
operations needed in pairing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Filter Places Calibration
open scoped Kronecker

namespace PolyGate

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def par (g : PolyGate X) (h : PolyGate Y) : PolyGate (X × Y) :=
  Matrix.GeneralLinearGroup.kronecker g h

theorem par_val (g : PolyGate X) (h : PolyGate Y) :
    (par g h).val = g.val ⊗ₖ h.val := rfl

theorem inv_par (g : PolyGate X) (h : PolyGate Y) :
    (par g h)⁻¹ = par g⁻¹ h⁻¹ := rfl

def reindex (e : X ≃ Y) : PolyGate X →* PolyGate Y :=
  Units.map (Matrix.reindexRingEquiv _ e).toMonoidHom

theorem reindex_val (e : X ≃ Y) (g : PolyGate X) :
    (reindex e g).val = g.val.submatrix e.symm e.symm := rfl

def conj (σ : Arch) : PolyGate X →* PolyGate X :=
  Matrix.GeneralLinearGroup.map (Polynomial.mapRingHom σ.toAlgHom.toRingHom)

theorem conj_val (σ : Arch) (g : PolyGate X) :
    (conj σ g).val = g.val.map (Polynomial.map σ.toAlgHom.toRingHom) := rfl

theorem eval_conj (z : ℂ) (σ : Arch) (g : PolyGate X) :
    (eval z (conj σ g)).val = MatrixHeight.run σ z g.val := by
  ext i j
  exact (Polynomial.eval₂_eq_eval_map σ.toAlgHom.toRingHom).symm

theorem natDegree_conj_le (σ : Arch) (g : PolyGate X) (i j : X) :
    ((conj σ g).val i j).natDegree ≤ (g.val i j).natDegree :=
  Polynomial.natDegree_map_le

end PolyGate

abbrev Program (X : Rack) := ∀ n b, PolyGate (X n b)

def Usable {p : Plan} (w : Waist p) (X : Rack) (g : Program X) : Prop :=
  ∃ d : ℕ → ℕ → ℕ, ∃ c : ℕ → ℕ → ℝ,
    p.Bounded (fun n b => p.t n b * w.S n * d n b) ∧ p.Cheap c ∧
    ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      MatrixHeight.MeanPolyBound (p.μ n) (d n b) (c n b) (g n b).val ∧
      MatrixHeight.MeanPolyBound (p.μ n) (d n b) (c n b) (g n b)⁻¹.val

namespace Usable

variable {p : Plan} {w : Waist p} {X Y : Rack}

lemma one : Usable w X (fun _ _ => 1) :=
  ⟨fun _ _ => 0, fun _ _ => 0, by simpa using Plan.Bounded.const (p := p) 0, .const 0,
    .of_forall fun _ => .of_forall fun _ => ⟨.one, .one⟩⟩

lemma inv {g : Program X} (h : Usable w X g) :
    Usable w X (fun n b => (g n b)⁻¹) := by
  obtain ⟨d, c, db, cb, hp⟩ := h
  exact ⟨d, c, db, cb, hp.mono fun _ hn => hn.mono fun _ hb => by simpa using hb.symm⟩

lemma mul {g h : Program X} (hg : Usable w X g) (hh : Usable w X h) :
    Usable w X (fun n b => g n b * h n b) := by
  obtain ⟨d, c, db, cb, hp⟩ := hg
  obtain ⟨d', c', db', cb', hp'⟩ := hh
  refine ⟨fun n b => d n b + d' n b, _, by simpa only [Nat.cast_add, mul_add] using db.add db',
    cb.add cb', ?_⟩
  filter_upwards [hp, hp'] with n hn hn'
  filter_upwards [hn, hn'] with b hb hb'
  refine ⟨hb.1.mul hb'.1, ?_⟩
  rw [mul_inv_rev, add_comm (d n b), add_comm (c n b)]
  exact hb'.2.mul hb.2

lemma par {g : Program X} {h : Program Y} (hg : Usable w X g) (hh : Usable w Y h) :
    Usable w (X.prod Y) (fun n b => PolyGate.par (g n b) (h n b)) := by
  obtain ⟨d, c, db, cb, hp⟩ := hg
  obtain ⟨d', c', db', cb', hp'⟩ := hh
  refine ⟨fun n b => d n b + d' n b, _, by simpa only [Nat.cast_add, mul_add] using db.add db',
    cb.add cb', ?_⟩
  filter_upwards [hp, hp'] with n hn hn'
  filter_upwards [hn, hn'] with b hb hb'
  exact ⟨hb.1.kronecker hb'.1, hb.2.kronecker hb'.2⟩

lemma reindex {g : Program X} (hg : Usable w X g)
    (e : ∀ n b, X n b ≃ Y n b) :
    Usable w Y (fun n b => PolyGate.reindex (e n b) (g n b)) := by
  obtain ⟨d, c, db, cb, hp⟩ := hg
  refine ⟨d, c, db, cb, hp.mono fun n hn => hn.mono fun b hb => ?_⟩
  have i := (e n b).symm.injective
  rw [← map_inv]
  exact ⟨hb.1.submatrix i i, hb.2.submatrix i i⟩

lemma congr {g h : Program X} (hg : Usable w X g)
    (e : ∀ᶠ n in p.U, ∀ᶠ b in cloud, g n b = h n b) :
    Usable w X h := by
  obtain ⟨d, c, db, cb, hp⟩ := hg
  refine ⟨d, c, db, cb, ?_⟩
  filter_upwards [e, hp] with n en hn
  filter_upwards [en, hn] with b eb hb
  rwa [← eb]

end Usable

/-!
## Uniform bounds for usable programs

Given any finite list, extract common witnesses by using these standard caps.
-/

variable {p : Plan}

def lanes (w : Waist p) (R : ℝ) (n b : ℕ) : ℕ := ⌊R / (p.t n b * w.S n)⌋₊

def tariff (p : Plan) (R : ℝ) (n b : ℕ) : ℝ :=
    R * p.h n ^ 3 / p.K n / p.t n b

theorem lanes_le (w : Waist p) {R : ℝ} (h : 0 ≤ R) (n b : ℕ) :
    p.t n b * w.S n * lanes w R n b ≤ R := by
  have t := mul_pos (p.t_pos n b) (w.S_pos n)
  exact (le_div_iff₀' t).mp (Nat.floor_le (div_nonneg h t.le))

theorem tariff_cheap (p : Plan) (R : ℝ) : p.Cheap (tariff p R) :=
  ⟨R, .of_forall fun n => .of_forall fun b => (mul_div_cancel₀ _ (p.t_pos n b).ne').le⟩

def Fare (w : Waist p) (R : ℝ) (X : Rack) (g : Program X) (n b : ℕ) : Prop :=
  MatrixHeight.MeanPolyBound (p.μ n) (lanes w R n b) (tariff p R n b) (g n b).val ∧
  MatrixHeight.MeanPolyBound (p.μ n) (lanes w R n b) (tariff p R n b) (g n b)⁻¹.val

variable {w : Waist p} {X : Rack} {g : Program X}

theorem Usable.fare (h : Usable w X g) :
    ∀ᶠ R in atTop, ∀ᶠ n in p.U, ∀ᶠ b in cloud, Fare w R X g n b := by
  obtain ⟨d, c, ⟨rd, db⟩, ⟨rc, cb⟩, pay⟩ := h
  filter_upwards [eventually_ge_atTop rd, eventually_ge_atTop rc] with R dr cr
  filter_upwards [db, cb, pay] with n dn cn pn
  filter_upwards [dn, cn, pn] with b db cb pb
  have ld : d n b ≤ lanes w R n b :=
    Nat.le_floor ((le_div_iff₀' (mul_pos (p.t_pos _ _) (w.S_pos _))).mpr (db.trans dr))
  have lc : c n b ≤ tariff p R n b :=
    (le_div_iff₀' (p.t_pos _ _)).mpr (cb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right cr (pow_pos (p.h_pos _) _).le) (p.K_pos _).le))
  exact ⟨pb.1.mono ld lc, pb.2.mono ld lc⟩

/-! ## Sampling circles -/

abbrev Phases := ℕ → Calibration.Phase

open scoped Topology

def Phases.tip (θ : Phases) : Calibration.Phase := limUnder cloud θ

theorem Phases.tendsto_tip (θ : Phases) : Tendsto θ cloud (𝓝 θ.tip) :=
  (cloud.map θ).le_nhds_lim

theorem Phases.tip_const (q : Calibration.Phase) : tip (fun _ => q) = q :=
  tendsto_nhds_unique (tendsto_tip _) tendsto_const_nhds

end OAI.NumberTheory.Transcendence.Schanuel.Pairing
