module
public import OAI.NumberTheory.ShaFiniteness.Jets.Wheel
public import OAI.NumberTheory.ShaFiniteness.Jets.TransferTrack

/-!
# Plugging scalar matrices into a workshop
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits NSA Pas Growth

variable (D : Script) {A : Obj.{0}} [HIdx A]

def mount (p : HP D.S A) : HMatrix A A D.K →+* D.R :=
  (Op.inflateHom p).comp Op.ofMatrixHom

variable {D} {p : HP D.S A} {X : HMatrix A A D.K}
    {q : Nat.Primes} {v : FinEmb D.K q}

lemma mount_apply : mount D p X = Op.inflate p (Op.ofMatrix X) := rfl

lemma mount_coeff {i j g} (h : (mount D p X).coeff i j g ≠ 0) :
    (mount D p X).coeff i j g = X (p i) (p j) := by
  rw [mount_apply, Op.coeff_inflate, Op.coeff_ofMatrix] at h ⊢
  split_ifs <;> simp_all

lemma mount_pure : (mount D p X).Pure := by
  simp [mount_apply, Op.pure_ofMatrix]

lemma mount_local (h : ★(LocalMat v X)) :
    (mount D p X).Local v := by
  refine ⟨mount_pure.supp, Op.integralAt_iff.mpr (fun i j g => ?_)⟩
  by_cases hz : (mount D p X).coeff i j g = 0
  · rw [hz]; standardize; simp
  rw [mount_coeff hz]
  standardize with h
  exact h ..

lemma mount_comm_gate (g : Gate) : Commute (mount D p X) (Op.gate g) := mount_pure.commute g

lemma snd_separate {ι κ R : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Ring R] (X : Matrix κ κ R) :
    Port.snd.infM X = separate (fun _ : ι => X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Port.infM, Port.vary, Port.snd, Port.Fiber, separate_apply]

section
variable {S : Obj.{0}} [HIdx S] {K : Type} [Field K] {v : FinEmb K q}

lemma gate_info (g : Gate) : IsUnit (Op.gate g : Op S K Gate) ∧
    Ring.inverse (Op.gate g : Op S K Gate) = Op.gate g⁻¹ := by
  rw [← Op.control_const, Op.inverse_control, ← Op.control_const]
  exact ⟨Op.unit_control _, by standardize; rfl⟩

def Robust (v : FinEmb K q) (X : Op S K Gate) : Prop := IsUnit X ∧ At v X

lemma Robust.mul {X Y : Op S K Gate} (h : Robust v X) (k : Robust v Y) :
    Robust v (X * Y) :=
  ⟨h.1.mul k.1, h.2.1.mul k.2.1, by
    rw [Ring.inverse_mul (.inl h.1)]
    exact k.2.2.mul h.2.2⟩

lemma Robust.inverse {X : Op S K Gate} (h : Robust v X) :
    Robust v (Ring.inverse X) :=
  ⟨h.1.ringInverse, h.2.2, by rw [Ring.inverse_inverse h.1]; exact h.2.1⟩

end

lemma mount_robust (h : ★ᵢ[A](IsUnit X ∧ LocalBoth v X)) :
    Robust v (mount D p X) := by
  obtain ⟨Y,h₁,h₂,fx,fy⟩ :
      ∃ Y, X * Y = 1 ∧ Y * X = 1 ∧ ★(LocalMat v X) ∧ ★(LocalMat v Y) := by
    standardize with h
    exact ⟨Ring.inverse X, Ring.mul_inverse_cancel _ h.1, Ring.inverse_mul_cancel _ h.1, h.2⟩
  let r : (HMatrix A A D.K)ˣ := ⟨X,Y,h₁,h₂⟩
  refine ⟨r.isUnit.map _, mount_local fx, ?_⟩
  rw [← map_inverse _ r.isUnit, Ring.inverse_unit]
  exact mount_local fy

lemma robust_gate (D : Script) (v : FinEmb D.K q) (g : Gate) :
    Robust v (Op.gate g : D.R) := by
  rw [Robust, At, (gate_info g).2]
  exact ⟨(gate_info g).1, (Op.good_gate (n := D.n) _).local v,
    (Op.good_gate (n := D.n) _).local v⟩

namespace Workshop
open EC

variable {E : EC.Geo} {u : Param} {M : Type} {D : ActData E u} {s : ℝ}
    (W : Workshop D s) (l : Layout u M) (S : Switch D.arena M) (i : u.Index)

lemma probe_both (X) :
    mount D.script W.probe X =
      mount D.script (W.both i) (hpInflate hpSnd X) := by
  rw [mount_apply, mount_apply, ← Op.inflate_ofMatrix, ← Op.inflate_subport,
    both, hpPair_snd]

lemma probe_bend (X) :
    Commute (mount D.script W.probe X) (W.bend l S i) := by
  rw [mount_apply, bend]
  exact (Op.pure_ofMatrix _).commute_inflate (W.orth_probe i).symm _

lemma probe_bend_inv (X) :
    Commute (mount D.script W.probe X) (Ring.inverse (W.bend l S i)) := by
  rw [mount_apply, bend_inv]
  exact (Op.pure_ofMatrix _).commute_inflate (W.orth_probe i).symm _

abbrev WheelIdx (D : ActData E u) (s : ℝ) (i : u.Index) :=
  Station u D.n s i ×ᵢ Probe u D.n s

@[internal] def rawMat (P : Pt) (a : Option (Arc E D.K)) :
    HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K :=
  ★[j := u.j D.n s i, k := u.k D.n s]((S.fixture i).forward P a j k)

lemma raw_mount (P a) :
    W.raw S i P a = mount D.script (W.both i) (rawMat S i P a) := rfl

lemma bend_robust (v : FinEmb D.K q) : Robust v (W.bend l S i) :=
  ⟨W.bend_unit .., (W.bend_good ..).local v, (W.bend_inv_good ..).local v⟩

variable {S i} {v : FinEmb D.K q} {P : Pt} {a : Option (Arc E D.K)}

lemma raw_robust (hp : (S.fixture i).Site P) (h : (S.fixture i).LocalPath v P a) :
    Robust v (W.raw S i P a) := by
  rw [raw_mount]
  apply mount_robust
  have hj := (u.j_sized D.large W.pos i).dyadic
  standardize with hj
  exact ⟨hp.forward_unit a hj _, h _ hj _⟩

lemma term_robust (hp : (S.fixture i).Site P) (h : (S.fixture i).LocalPath v P a) :
    Robust v (W.term l S i P a) :=
  ((W.bend_robust l S i v).inverse.mul (W.raw_robust hp h)).mul (W.bend_robust ..)

lemma ride_at (σ) (P : u.Index → Pt) (a : u.Index → Option (Arc E D.K))
    (hp : ∀ i, (S.fixture i).Site (P i)) (h : ∀ i, (S.fixture i).LocalPath v (P i) (a i)) :
    At v (W.ride l S σ P a) := by
  suffices Robust v (W.ride l S σ P a) from this.2
  unfold ride
  induction wheel u with
  | nil => simpa using robust_gate D.script v ((perm D l σ)⁻¹)
  | cons i _ ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact (W.term_robust l (hp i) (h i)).mul ih

lemma center_at (σ) (P : u.Index → Pt) (hp : ∀ i, (S.fixture i).Site (P i))
    (v : FinEmb D.K D.arena.p) :
    At v (W.ride l S σ P (fun _ => none)) :=
  W.ride_at l σ P _ hp (fun i => (hp i).local_none D.arena.need v)

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
