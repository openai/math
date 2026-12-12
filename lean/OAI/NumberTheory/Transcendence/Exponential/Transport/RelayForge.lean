module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.RelayData
public import OAI.NumberTheory.Transcendence.Shared.ProdRightComm

/-!
# Installing the commanded motion

We lift the drive instructions to the full register. The drive sees
the lower polynomial action but not the central variables, so we must
compare its ideal actions and gauge with their counterparts for the
full layout. On the good rows these agree, and the fraction lost
is small.

Then we can produce the gates for the relay, control them through
the p-adic bridge, and give the word synthesis for reference decoding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport
open Matrix MatrixApprox PolyAction Lift Layout Groups Fintype
open scoped Kronecker

-- Nested state spaces over finite types.
set_option synthInstance.maxSize 1024

namespace Relay.Kit
variable (P : Kit)

abbrev UnitMat (A : Type) := Matrix P.DriveSt P.DriveSt A
abbrev Gates := Transport.Gates P.S P.H P.L.Axis P.cmd

variable {A B : Type}

def plusPages [Semiring A] (M : P.UnitMat A) :
    Matrix (P.H × P.L.Leaf) (P.H × P.L.Leaf) A :=
  reindex (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) (M ⊗ₖ 1)

/-- Install a motion gate. -/
def install [Semiring A] (M : P.UnitMat A) := P.L.inflate (P.plusPages M)

lemma install_mul [CommSemiring A] (M N : P.UnitMat A) :
    P.install (M * N) = P.install M * P.install N := by
  simp [install, plusPages, inflate, ← mul_kronecker_mul]

lemma map_install [Semiring A] [Semiring B] (M : P.UnitMat A) (f : A →+* B) :
    (P.install M).map f = P.install (M.map f) := by
  rw [install, install, map_inflate, plusPages, map_reindex, map_kronecker]
  simp [plusPages]

lemma near_install [NormedField A] {M N : P.UnitMat A} {r e : ℝ}
    (h : Near (r * card P.DriveSt) e M N) :
    Near (r * card P.State) e (P.install M) (P.install N) := by
  apply P.L.near_inflate
  rw [← card_congr (Equiv.prodAssoc P.H P.L.book.Lower P.L.book.Pages), card_prod,
    Nat.cast_mul, ← mul_assoc, ← add_zero e]
  exact (h.kronecker_right MatSmall.one).reindex _ _

lemma plusPages_apply [Semiring A] (M : P.UnitMat A) (j i : P.H × P.L.Leaf) :
    P.plusPages M j i =
      if j.2.2 = i.2.2 then M (j.1,j.2.1) (i.1,i.2.1) else 0 := by
  simp [plusPages, one_apply]

lemma replace_install [Field A] {M : P.UnitMat A}
    (c : Matrix P.H P.H A) (g : P.H → P.H → Matrix P.V P.V A)
    (h : ∀ j i v u, M (j,v) (i,u) = c j i * P.v.rep P.S.deg (g j i) v u) :
    RankErr P.η (P.install M) (P.L.inflate (.of fun j i =>
      c j.1 i.1 * P.L.book.H (1 ⊗ₖ g j.1 i.1) j.2 i.2)) := by
  refine RankErr.mono ?_ P.waste
  apply RankErr.reindex
  apply RankErr.kronecker_right
  refine RankErr.of_rows (fun i => ¬ P.L.book.Good i.2) ?_ ?_
  · rintro ⟨j,v⟩ ⟨i,u⟩ hv
    rw [plusPages_apply, of_apply, h, P.L.book.H_good _ (not_not.mp hv), one_apply]
    split_ifs
    · rw [mul_one]; rfl
    · rw [mul_zero, mul_zero]
  · rw [card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun (_ : P.H) v => ¬ P.L.book.Good v)), card_sigma, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, card_prod, Nat.cast_mul, Nat.cast_mul,
      mul_left_comm P.L.book.waste, Book.waste, div_mul_cancel₀ _ (by positivity)]

abbrev err := Score.err P.t P.ε P.State

lemma err_nonneg : 0 ≤ P.err := mul_nonneg P.limit_pos.le (by positivity)

private lemma past [NormedField A] {M N Z : P.Gate A} {r a : ℝ}
    (h : Near (P.η * card P.State) a M N) (hr : RankErr r N Z)
    (hle : P.η + r ≤ P.limit) :
    Near P.err a M Z :=
  (h.trans_lowRank hr.low).mono (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hle (by positivity)) le_rfl

lemma near_wire {M N : P.UnitMat ℂ} {a : ℝ}
    (h : Near (P.η * card P.DriveSt) a M N)
    {R : P.L.System} {c : Matrix P.H P.H ℂ} {g : P.H → P.H → GL P.V ℤ}
    (hr : ∀ j i v u, N (j,v) (i,u) = c j i * P.v.rep P.S.deg (R.lin (g j i)) v u) :
    Near P.err a (P.install M) (R.wire c g) :=
  P.past (P.near_install h) (P.replace_install c (fun j i => R.lin (g j i)) hr)
    (P.sum_limit le_rfl le_rfl)

/-- Algebraic command family. -/
def table (G : P.Gates) (α : P.ι → qbar) : P.Cmd → P.Gate qbar :=
  Sum.elim (fun i => P.install (G i))
    (Sum.elim (fun x => P.shear x α) (fun y => P.seed y qbar))

/-- Reference ideal family. -/
def ideal (α : P.ι → ℂ) : P.Cmd → P.Gate ℂ :=
  Sum.elim (fun i => (P.left α).refH (P.panel.g i) (P.panel.move i))
    (Sum.elim (fun x => P.shear x α) (fun y => P.seed y ℂ))

abbrev prec (L : ℕ) := -((P.S.s : ℝ) ^ L)
abbrev first := P.prec (P.S.B - 1)
abbrev second := P.prec (P.S.B + 3)
abbrev third := P.prec (P.S.B + 12)

lemma near_ideal {G : P.Gates} (hr : RefOK P.v P.panel P.η G) (α : P.ι → qbar)
    (a : P.Cmd) :
    Near P.err P.first
      ((P.table G α a).map qbar.val.toRingHom)
      (P.ideal (qbar.val ∘ α) a) := by
  rcases a with (i|x|y)
  · simp only [table, ideal, Sum.elim_inl, map_install]
    rw [System.refH_wire]
    refine P.near_wire (hr.near i) ?_
    intro j k v u
    rw [basisMap_apply]
    split_ifs with h
    · simp only [Panel.ideal, of_apply, ite_eq_left h, one_mul]
      rfl
    · simp only [Panel.ideal, of_apply, ite_eq_right h, zero_mul]
  · simp only [table, ideal, Sum.elim_inr, Sum.elim_inl, map_shear]
    exact (Near.refl ..).mono P.err_nonneg le_rfl
  · simp only [table, ideal, Sum.elim_inr, map_seed]
    exact (Near.refl ..).mono P.err_nonneg le_rfl

lemma terminal_wire {G : P.Gates} {δ σ : GK P.K}
    (ht : TerminalOK P.v P.panel P.wt P.c P.η δ σ G) (β : P.ι → qbar) :
    ∃ u : P.H → GL P.V ℤ, (∀ j, P.S.Box P.wt P.c (u j)) ∧
      ∀ i : P.cmd, ∃ c : Matrix P.H P.H ℂ,
        (∀ j k, c j k ≠ 0 →
          P.panel.center u (P.aux δ σ) j = P.panel.center u (P.aux δ σ) k) ∧
        Near P.err P.third
          ((P.table G β (.inl i)).map (rightEmb σ))
          ((P.right δ σ (rightEmb σ ∘ β)).wire c (fun j k => u j * (u k)⁻¹)) := by
  obtain ⟨u, hu, h⟩ := ht
  refine ⟨u, hu, fun i => ?_⟩
  obtain ⟨Z, hZ, hz⟩ := h i
  choose c hc hed using hZ
  refine ⟨.of c, hc, ?_⟩
  simp only [table, Sum.elim_inl, map_install]
  refine P.near_wire hz ?_
  exact hed

/-! ## p-adic transfer -/

def uniform [CommSemiring A] (g : Matrix P.V P.V A) : P.Gate A :=
  blockDiagonal (fun _ => P.L.hBlock g)

lemma uniform_install [Field A] (g : Matrix P.V P.V A) :
    RankErr P.η (P.install (1 ⊗ₖ P.v.rep P.S.deg g)) (P.uniform g) := by
  convert P.replace_install (M := 1 ⊗ₖ P.v.rep P.S.deg g)
    1 (fun _ _ => g) (fun _ _ _ _ => rfl) using 1
  ext ⟨⟨v,p⟩,xy,j⟩ ⟨⟨u,q⟩,rs,i⟩
  rw [uniform, blockDiagonal_apply, inflate_apply]
  by_cases hh : j = i <;> simp [hBlock, one_apply, ite_and, hh]

abbrev PortGate := P.Gate ℂ_[P.p]

/-- The p-adic gateway (backwards). -/
def gate : Coord P.State P.State ℂ_[P.p] :=
  .ofRightInv (P.uniform P.R.tr⁻¹.val) (P.uniform P.R.tr.val) (by
    rw [uniform, uniform, ← blockDiagonal_mul]
    simp [hBlock_mul]
    exact blockDiagonal_one)

lemma through {M N : P.PortGate} (h : N * P.uniform P.R.tr.val = P.uniform P.R.tr.val * M) :
    P.gate.change P.gate N = M := by
  rw [Coord.change_eq_iff, eq_comm, Coord.change_eq_iff_comm]
  exact h.symm

lemma through_seed (y : P.Seed) :
    P.gate.change P.gate (P.seed y _) = P.seed y _ := by
  refine P.through ?_
  rw [uniform, seed, rawY, blockDiagonal_mul_route, route_mul_blockDiagonal]
  refine congrArg _ (funext fun s => ?_)
  rw [hBlock_yBlock, P.invariant_Y y _ y.fixed.tr]

variable (ρ : qbar →+* ℂ_[P.p])

lemma through_shear (x : P.Shear) (α : P.ι → qbar) :
    P.gate.change P.gate (P.shear x (P.X.rowP ρ α)) = P.shear x (ρ ∘ α) := by
  refine P.through ?_
  rw [uniform, shear, shear, rawX, rawX, blockDiagonal_mul_route, route_mul_blockDiagonal]
  refine congrArg _ (funext fun s => ?_)
  rw [xBlock_hBlock, P.ribbon_mul x _ _ _ P.projects.tr,
    Pair.rowP, vecMul_vecMul, Units.inv_mul, vecMul_one]

lemma through_install {G G' : P.Gates} {δ : GK P.K}
    (hb : BridgeOK ρ P.v P.η δ G G') (i : P.cmd) :
    Near P.err P.second ((P.install (G i)).map (leftEmb ρ δ))
      (P.gate.change P.gate ((P.install (G' i)).map ρ)) := by
  rw [map_install, map_install]
  refine P.past (r := P.η + P.η) (P.near_install (hb.near i)) ?_
    (le_trans (by linarith : _ ≤ 3 * P.η) P.tol)
  rw [install_mul, install_mul, glCopies_val, glCopies_val, View.gauge_inv_val]
  refine RankErr.mul (RankErr.mul_right ?_ _) ?_
  · have h : P.v.D⁻¹ = glCopies P.L.Col P.R.tr⁻¹ := by rw [map_inv]; rfl
    rw [h]
    exact P.uniform_install P.R.tr⁻¹.val
  · exact P.uniform_install P.R.tr.val

open Filter Topology

lemma continuous_shear [NormedField A] (x : P.Shear) : Continuous (P.shear x (A := A)) := by
  let r (i : P.ι) : C(P.ι → A, A) := ⟨(· i), continuous_apply i⟩
  refine continuous_matrix fun i j => (P.shear x r i j).continuous.congr fun β => ?_
  exact congr($(P.map_shear x r (ContinuousMap.evalAlgHom A A β).toRingHom) i j)

lemma near_shear (α : P.ι → qbar) :
    ∀ᶠ β in 𝓝 (P.X.rowP ρ α), ∀ x,
      Near P.err P.second (P.shear x (ρ ∘ α)) (P.gate.change P.gate (P.shear x β)) := by
  refine eventually_all.mpr fun x => ?_
  rw [← P.through_shear ρ x α]
  let M (β) := P.gate.change P.gate (P.shear x β)
  have hc : Continuous M :=
    (continuous_const.matrix_mul (P.continuous_shear x)).matrix_mul continuous_const
  have h : ∀ᶠ β in 𝓝 (P.X.rowP ρ α), MatSmall P.second (M (P.X.rowP ρ α) - M β) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [(hc.matrix_elem i j).continuousAt.eventually
      (Metric.ball_mem_nhds _ (Real.exp_pos P.second))] with β hb
    rw [dist_comm, dist_eq_norm] at hb
    exact hb.le
  exact h.mono fun _ hb => hb.near.mono P.err_nonneg le_rfl

lemma through_table {G G' : P.Gates} {δ : GK P.K}
    (hb : BridgeOK ρ P.v P.η δ G G')
    (α : P.ι → qbar) (hfix : (δ : GQ) ∘ α = α) :
    ∃ r : ℝ, 0 < r ∧
      ∀ β : P.ι → qbar, ‖ρ ∘ β - P.X.rowP ρ α‖ < r →
        ∀ a : P.Cmd,
          Near P.err P.second ((P.table G α a).map (leftEmb ρ δ))
            (P.gate.change P.gate ((P.table G' β a).map ρ)) := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (P.near_shear ρ α)
  refine ⟨r,hr,fun β hβ a => ?_⟩
  rcases a with (i|x|y)
  · exact P.through_install ρ hb i
  · have hα : leftEmb ρ δ ∘ α = ρ ∘ α := congrArg (ρ ∘ ·) hfix
    simp only [table, Sum.elim_inr, Sum.elim_inl, map_shear, hα]
    exact h (by rwa [dist_eq_norm]) x
  · simp only [table, Sum.elim_inr, map_seed, through_seed]
    exact (Near.refl ..).mono P.err_nonneg le_rfl

/-! ## Synthesis of the payload word

In the ideal action the Weyl relation produces a central step,
as in § "Central shifts from bounded words" of EP. The two
excitation levels give two digits; our large modulus permits
the full remainder digit in one shear.

No smallness at intermediate displacements is needed for this
synthesis: we decode only the final central shift.
-/

variable (α : P.ι → ℂ)

/-- Synthesis by at most k commands. -/
def Plays (k : ℕ) (M : P.Gate ℂ) :=
  ∃ w : List P.Cmd, w.length ≤ k ∧ (w.map (P.ideal α)).prod = M

lemma plays (a : P.Cmd) : P.Plays α 1 (P.ideal α a) :=
  ⟨[a], le_refl _, by simp⟩

section
variable {P α} {k k' : ℕ} {M N : P.Gate ℂ}

lemma Plays.mono (h : P.Plays α k M) (hle : k ≤ k') :
    P.Plays α k' M := by
  obtain ⟨w,hw,h⟩ := h; exact ⟨w,hw.trans hle,h⟩

lemma Plays.mul (h : P.Plays α k M) (h' : P.Plays α k' N) :
    P.Plays α (k+k') (M*N) := by
  obtain ⟨w,hw,rfl⟩ := h; obtain ⟨v,hv,rfl⟩ := h'
  exact ⟨w++v, by simpa using Nat.add_le_add hw hv, by simp⟩
end

def Probe (k : ℕ) (z : P.L.ZDir ℤ) :=
  P.Plays α k ((P.left α).Z P.H z)

section
variable {P α} {k k' : ℕ}

lemma Probe.mono {z} (h : P.Probe α k z) (hle : k ≤ k') :
    P.Probe α k' z := Plays.mono h hle

lemma Probe.add {z z'} (h : P.Probe α k z) (h' : P.Probe α k' z') :
    P.Probe α (k+k') (z+z') := by
  rw [Probe, ← System.Z_mul]
  exact Plays.mul h h'

lemma probe_sum {ι : Type} [Fintype ι] {z : ι → P.L.ZDir ℤ}
    (h : ∀ i, P.Probe α k (z i)) : P.Probe α (card ι * k) (∑ i, z i) := by
  classical
  rw [← Finset.card_univ]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Probe, System.Z_zero]
    exact ⟨[], by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, Nat.add_comm]
    exact (h i).add ih
end

lemma shear_plays (x : P.Shear) :
    P.Plays α 1 ((P.left α).X P.panel.frame (P.Xarg x)) := by
  rw [← shear_left]
  exact P.plays α (.inr (.inl x))

lemma motion_plays (i : P.cmd) :
    P.Plays α 1 ((P.left α).refH (P.panel.g i) (P.panel.move i)) :=
  P.plays α (.inl i)

/-- Result of exciting a seed with a drive word. -/
def grown (w : List P.cmd) (y : P.Seed) :=
  (w.map P.panel.g).prod.val * P.Yarg y

lemma seed_plays (w : List P.cmd) (y : P.Seed) :
    P.Plays α (2*w.length+1) ((P.left α).Y P.panel.frame (P.grown w y)) := by
  induction w with
  | nil =>
    simp only [grown, List.map_nil, List.prod_nil, Units.val_one, Matrix.one_mul]
    rw [← seed_left]
    exact P.plays α (.inr (.inr y))
  | cons i w ih =>
    obtain ⟨j,hg,hm⟩ := P.valid.inverse i
    have h := ((P.motion_plays α i).mul ih).mul (P.motion_plays α j)
    rw [hg, hm, System.refH_Y_inv] at h
    · rw [grown, List.map_cons, List.prod_cons, Units.val_mul, Matrix.mul_assoc]
      exact h.mono (by rw [List.length_cons]; omega)
    · intro k; rw [P.valid.compat]; rfl

lemma couple (x : P.Shear) (w : List P.cmd) (y : P.Seed) :
    P.Probe α (4*w.length+4) (P.Xarg x * P.grown w y) := by
  have h := ((P.shear_plays α (-x)).mul (P.seed_plays α w (-y))).mul
    ((P.shear_plays α x).mul (P.seed_plays α w y))
  have e : P.grown w (-y) = - P.grown w y := by
    rw [grown, grown, Yarg_neg, Matrix.mul_neg]
  rw [e, Xarg_neg, System.commutator] at h
  exact h.mono (by omega)

/-- A pulse in one cell. -/
def pulse (c : P.L.Cell) : (P.ι → ℤ) →+ P.L.ZDir ℤ where
  toFun v := of fun i j => if (j,i.1) = c then v i.2 else 0
  map_zero' := by ext; simp
  map_add' v w := by ext; simp [ite_add_ite]

lemma pulse_apply (c v i j) :
    P.pulse c v i j = if (j,i.1) = c then v i.2 else 0 := rfl

lemma pulse_eq (x : P.Shear) (y : P.Seed) (g : Matrix P.V P.V ℤ) :
    P.pulse (y.j,x.i) (x.q • (P.π *ᵥ (g *ᵥ y.vec))) =
      P.Xarg x * (g * P.Yarg y) := by
  ext ⟨i,t⟩ j
  simp [pulse_apply, mul_apply, Xarg, Yarg, mulVec, dotProduct,
    Finset.mul_sum, mul_assoc, ite_and, -mulVec_mulVec]

lemma excite_pulse {v : P.ι → ℤ} (hv : CanExcite P.R P.S P.π P.wt P.c P.panel.g v)
    (c : P.L.Cell) (q : ℤ) (hq : q.natAbs * P.S.M ^ P.d ≤ P.S.width P.D) :
    P.Probe α (P.c * (4*P.c+4)) (P.pulse c (q • v)) := by
  obtain ⟨t, _, ht, e, he, he', w, hw, rfl⟩ := hv
  let x : P.Shear := ⟨c.2,q,hq⟩
  let y (i : t) : P.Seed := ⟨c.1,e i,he i,he' i⟩
  rw [Finset.smul_sum, map_sum]
  refine Probe.mono (probe_sum (k := 4*P.c+4) (fun i => ?_)) (Nat.mul_le_mul_right _ ht)
  convert (P.couple α x (w i) (y i)).mono (show _ ≤ 4*P.c+4 by have := hw i; omega) using 1
  exact P.pulse_eq x (y i) _

lemma room : P.S.M ^ P.d * P.S.M ^ P.d ≤ P.S.width P.D := by
  rw [Scale.M, Scale.width, ← pow_mul, ← pow_add]
  have h : P.D + 2 * (P.S.B * P.d) ≤ P.S.L := P.level_gap
  exact Nat.pow_le_pow_right P.S.s_pos (by omega)

lemma digits (c : P.L.Cell) (i : P.ι) (v : ℕ) (hv : v ≤ P.S.width P.D) :
    P.Probe α (2 * (P.c * (4*P.c+4))) (P.pulse c (Pi.single i (v : ℤ))) := by
  let m := P.S.M ^ P.d
  have hm : 0 < m := pow_pos P.S.M_pos _
  have hlo := P.excite_pulse α (P.excite.low i) c (v % m : ℕ)
    (by rw [Int.natAbs_natCast]; exact (Nat.mul_le_mul_right _ (Nat.mod_lt _ hm).le).trans P.room)
  have hhi := P.excite_pulse α (P.excite.high i) c (v / m : ℕ)
    (by rw [Int.natAbs_natCast]; exact (Nat.div_mul_le_self _ _).trans hv)
  rw [two_mul]
  convert hlo.add hhi using 1
  rw [← map_add]
  congr 1
  ext j
  by_cases h : j = i
  · simp [h]
    exact_mod_cast (Nat.mod_add_div' v m).symm
  · simp [h]

abbrev Payload := P.S.Payload P.L.Cell P.ι P.D

def encode (w : P.Payload) : P.L.ZDir ℤ :=
  of fun i j => ((w (j,i.1) i.2).val : ℤ)

lemma synthesis (w : P.Payload) : P.Probe α P.t (P.encode w) := by
  have hp := probe_sum (fun c => probe_sum (fun i =>
    P.digits α c i (w c i).val (w c i).val_lt.le))
  unfold t count
  convert hp using 1
  ext i j
  simp [encode, Matrix.sum_apply, pulse_apply, Pi.single_apply]

/-! ## Reference decoding -/

lemma decode_reindex {D U : Type} [Fintype D] [Fintype U] (g : Coord P.State D ℂ) (e : D ≃ U)
    (M : P.Gate ℂ) :
    let g' := (g.reindex (.refl _) e).symm
    g'.change g' M = reindex e e (g.symm.change g.symm M) :=
  g.symm.reindex_change g.symm e (.refl _) e (.refl _) M

abbrev Label := P.ι → P.L.Zn
abbrev Grid := P.S.Grid P.L.Cell P.ι

def shuffle : (P.L.Model P.Label × P.L.Shell P.H) ≃ (P.Aux × P.Grid) :=
  prodRightComm ..

lemma shift_eq (z : P.Grid) :
    shiftMatrix P.Aux z = reindex P.shuffle P.shuffle
      (blockDiagonal fun _ => P.L.onCells (fun c => basisMap ℂ (· + z c))) := by
  ext ⟨⟨b,t⟩,y⟩ ⟨⟨a,s⟩,x⟩
  by_cases ht : t = s <;>
    simp [shuffle, prodRightComm_symm, prodRightComm_apply, blockDiagonal_apply, shiftMatrix,
      onCells_apply, basisMap_apply, ht, ite_and, Finset.prod_ite_zero, funext_iff]

lemma decode_reference (hc : P.ctr.Reference P.X α P.μ) :
    ∃ g : Coord P.State (P.Aux × P.Grid) ℂ,
      g.Small ((P.S.s : ℝ) ^ (P.S.B - 2)) ∧
      ∀ x : P.Payload,
        ∃ w : List P.Cmd, w.length ≤ P.t ∧
          RankErr P.ε (g.symm.change g.symm (w.map (P.ideal α)).prod)
            (shiftMatrix P.Aux (P.S.displace x)) := by
  obtain ⟨g,hg,h⟩ := hc
  refine ⟨(P.L.refBasis g P.H).reindex (.refl _) P.shuffle, ?_, fun x => ?_⟩
  · apply Coord.Small.reindex
    refine (P.L.refBasis_small g P.H hg).mono ?_
    calc
      _ ≤ (P.S.s : ℝ) * (P.S.s : ℝ) ^ P.S.a := by gcongr; exact P.cells
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ P.s1 (by have := P.acc_gap; omega)
  obtain ⟨w,hl,hw⟩ := P.synthesis α x
  refine ⟨w,hl,?_⟩
  rw [hw, decode_reindex, shift_eq]
  apply RankErr.reindex
  refine ((P.left α).decode_Z g P.H (P.encode x) P.μ
    (w := fun c => basisMap ℂ (· + P.S.displace x c))
    (fun c => ?_)).mono (P.fee_limit.trans P.limit_le)
  have he : ivec _ (P.L.cell (P.encode x) c) = P.S.displace x c := by
    ext; simp [ivec, cell, encode, Scale.displace]
  rw [step_left, ← he]
  refine h _ (fun i => ?_)
  change ((x c i).val : ℤ).natAbs ≤ _
  rw [Int.natAbs_natCast]
  exact le_trans (x c i).val_lt.le
    (Nat.pow_le_pow_right P.S.s_pos (Nat.sub_le_sub_left (show 1 ≤ P.D by unfold D slack; omega) _))

end Relay.Kit
end OAI.NumberTheory.Transcendence.Exponential.Transport
