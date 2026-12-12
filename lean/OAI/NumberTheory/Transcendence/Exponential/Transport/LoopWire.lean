module

public import OAI.NumberTheory.Transcendence.Curves.Taylor.Step
public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopAmp
public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopDress
public import Mathlib.NumberTheory.Padics.Complex
import OAI.NumberTheory.Transcendence.Curves.Localization.Geometry
import OAI.NumberTheory.Transcendence.Shared.PowerGrade

/-!
# Wires in a disk

Specifications for running sheet+wake transports along paths in a punctured
line. There are two connections: on the sheets (growing geometric complexity)
and in the payload (polynomial amplifier of a fixed unipotent connection).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop

open Curves Continuation Kernel MatrixApprox
open scoped Classical Kronecker PowerSeries
open Real (exp)

/-- Ground line with vertices in a fixed disk. -/
structure Ground (p : ℕ) [Fact p.Prime] where
  k : Type
  [field : Field k]
  [charZero : CharZero k]
  L : Line k
  emb : k →+* qbar
  V : Type
  pt : V → qbar
  regular (x) : L.d.eval₂ emb (pt x) ≠ 0
  z : V → U (L.poles (qbar.val.toRingHom.comp emb))
  pt_eq (x) : qbar.val (pt x) = z x
  dense : DenseRange z
  ρ : qbar →+* ℂ_[p]
  t : ℝ
  tpos : 0 < t
  int (x) : ‖ρ (pt x)‖ ≤ 1
  close (x y) : ‖ρ (pt y) - ρ (pt x)‖ ≤ exp (-t)
  disk (x a) : ‖a - ρ (pt x)‖ < 1 → L.d.eval₂ (ρ.comp emb) a ≠ 0

attribute [instance] Ground.field Ground.charZero

variable {p : ℕ} [Fact p.Prime]

namespace Ground
variable (G : Ground p)

abbrev φ : G.k →+* ℂ := qbar.val.toRingHom.comp G.emb
abbrev marks : Finset ℂ := G.L.poles G.φ

def r : ℝ := exp (-(G.t/10))
instance : Fact (0 < G.r) := ⟨Real.exp_pos _⟩

lemma r_lt : G.r < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith [G.tpos])

def w (x : G.V) : ℂ_[p] := G.ρ (G.pt x)

lemma close_r (x y) : ‖G.w y - G.w x‖ ≤ G.r :=
  (G.close x y).trans (Real.exp_le_exp.mpr (by linarith [G.tpos]))

structure Arch (σ : qbar →+* ℂ) : Prop where
  emb : σ.comp G.emb = G.φ
  pt (x) : σ (G.pt x) = G.z x

structure FinitePlace (σ : qbar →+* ℂ_[p]) : Prop where
  emb : σ.comp G.emb = G.ρ.comp G.emb
  pt (x) : σ (G.pt x) = G.w x

lemma arch : G.Arch qbar.val.toRingHom := ⟨rfl,G.pt_eq⟩
lemma finitePlace : G.FinitePlace G.ρ := ⟨rfl,fun _ => rfl⟩

end Ground

def SeriesCheap {J : Type} (H : Matrix J J (PowerSeries qbar)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    Arith.affineHeight (Arith.jetCoeffs n (Function.uncurry H)) ≤ C * (n+1)

open PowerSeries in
/-- Fixed connection data. -/
structure Track (G : Ground p) (J : Type) [DecidableEq J] [Fintype J] where
  c : System G.marks J
  growth : ∃ N : ℕ, ∀ R : ℝ, 1 ≤ R → ∀ {x y},
    Edge (exp R) x y → MatSmall (R*N) (c.T (direct x y))
  H : G.V → Matrix J J qbar⟦X⟧
  I : G.V → Matrix J J qbar⟦X⟧
  cheapH (x) : SeriesCheap (H x)
  cheapI (x) : SeriesCheap (I x)
  archH {σ} : G.Arch σ → ∀ x, (H x).map (map σ) = c.H (G.z x)
  archI {σ} : G.Arch σ → ∀ x, (I x).map (map σ) = c.I (G.z x)
  diskH : G.V → Matrix J J (Tate ℂ_[p] G.r)
  diskI : G.V → Matrix J J (Tate ℂ_[p] G.r)
  finiteH {σ} : G.FinitePlace σ → ∀ x, (H x).map (map σ) = (diskH x).map Tate.forget
  finiteI {σ} : G.FinitePlace σ → ∀ x, (I x).map (map σ) = (diskI x).map Tate.forget
  B : G.V → G.V → Matrix J J ℂ_[p]
  shift (x y) : diskI y * (diskH x).map (Tate.translate (G.close_r x y)) =
    (B x y).map (algebraMap ℂ_[p] _)
  trans (x y z) : B y z * B x y = B x z

/-- Fixed integer exponents. -/
structure Levels where
  a : ℕ
  b : ℕ
  e : ℕ
  wide : a + 1000 ≤ b
  epos : 0 < e

namespace Levels
variable (L : Levels) (s d : ℕ)

/-- Modest log size and reference precision. -/
def u : ℝ := (s : ℝ) ^ (L.b-1)

/-- Height allowance at depth offset d. -/
def cost : ℝ := (s : ℝ) ^ (L.b + d*2 + 1)

/-- Disk precision at offset d. -/
def acc : ℝ := (s : ℝ) ^ (L.b+d-1)

/-- Localization precision. -/
def loc : ℝ := (s : ℝ) ^ (L.b+12)

/-- Packet width per state. -/
abbrev jets : ℕ := s ^ L.b

/-- Degree budget of amplifier. -/
abbrev degree : ℕ := s ^ L.a

lemma u_nonneg : 0 ≤ L.u s := by unfold u; positivity
lemma cost_nonneg : 0 ≤ L.cost s d := by unfold cost; positivity
lemma acc_nonneg : 0 ≤ L.acc s d := by unfold acc; positivity
lemma loc_nonneg : 0 ≤ L.loc s := by unfold loc; positivity

lemma u_le_cost (hs : 1 ≤ s) : L.u s ≤ L.cost s d :=
  pow_le_pow_right₀ (by exact_mod_cast hs) (by omega)

lemma u_le_acc (hs : 1 ≤ s) : L.u s ≤ L.acc s d :=
  pow_le_pow_right₀ (by exact_mod_cast hs) (by omega)

lemma u_le_loc (hs : 1 ≤ s) : L.u s ≤ L.loc s :=
  pow_le_pow_right₀ (by exact_mod_cast hs) (by omega)

end Levels

/-- Variable cover and amplifier at base s. We use geometrically regular covers. -/
structure Race (G : Ground p) (J : Type) [DecidableEq J] [Fintype J]
    (L : Levels) (s : ℕ) where
  Y : Type
  [dec : DecidableEq Y]
  [finite : Fintype Y]
  [nonempty : Nonempty Y]
  amp : Amp J Y (L.degree s)
  A : Cover G.L
  hc : IsCoveringMap (A.proj G.φ)
  deg_pos : 0 < A.deg
  size : A.deg ≤ s^L.e
  split : (A.map G.emb).SplitBy (A.map G.emb)
  reg : (A.map G.emb).Regular
  unit : ‖(A.deg : ℂ_[p])‖ = 1
  connect {σ} (h : G.FinitePlace σ) (x y) : A.DiskConnected G.emb σ (G.pt x) (G.pt y)

attribute [instance] Race.dec Race.finite Race.nonempty

section Link
variable {α β γ δ K : Type*} [NormedField K]

/-- Near a controlled surrogate (itself allowed low rank error). -/
def Link [Fintype α] (r h v : ℝ) (A B : Matrix β α K) : Prop :=
  ∃ B', LowRank r (B-B') ∧ MatSmall h B' ∧ Near r (h-v) A B'

variable [Fintype α] {r h v : ℝ} {A B : Matrix β α K}

lemma link_of_small (h₁ : MatSmall h B) (h₂ : Near r (h-v) A B) : Link r h v A B :=
  ⟨B, by rw [sub_self]; exact LowRank.zero.mono h₂.nonneg, h₁, h₂⟩

namespace Link

lemma mono (e : Link r h v A B) {r' h' v'}
    (hr : r ≤ r') (hh : h ≤ h') (hv : v' ≤ v) : Link r' h' v' A B := by
  obtain ⟨_,hrank,hsmall,hnear⟩ := e
  exact ⟨_,hrank.mono hr,hsmall.mono hh,hnear.mono hr (sub_le_sub hh hv)⟩

lemma near (e : Link r h v A B) : Near (r+r) (h-v) A B := by
  obtain ⟨_,hrank,_,hnear⟩ := e
  exact hnear.trans_lowRank (by simpa using hrank.neg)

lemma refl (e : MatSmall h A) (hr : 0 ≤ r) (v : ℝ) : Link r h v A A :=
  link_of_small e ((Near.refl _ _).mono hr le_rfl)

lemma diag (e : Link r h v A B) (hv : 0 ≤ v) (v' : ℝ) : Link r (h+1) v' A A := by
  obtain ⟨B',_,hb,hn⟩ := e
  obtain ⟨A',hr,ha⟩ := hn.corrected'
  refine ⟨A',hr,?_,hr.near _⟩
  simpa [max_eq_right (sub_le_self h hv)] using ha.add hb

lemma submatrix [Fintype γ] (e : Link r h v A B) (f : δ → β) (g : γ → α) :
    Link r h v (A.submatrix f g) (B.submatrix f g) := by
  obtain ⟨_,hrank,hsmall,hnear⟩ := e
  exact ⟨_,hrank.submatrix ..,hsmall.submatrix f g,hnear.submatrix ..⟩

lemma mul [Fintype γ] {r' h' : ℝ} {C D : Matrix α γ K}
    (e : Link r h v A B) (e' : Link r' h' v C D) (hv : 0 ≤ v) :
    Link (r+r') (h+h'+Real.log (Fintype.card α)+2) v (A*C) (B*D) := by
  obtain ⟨_,hrank,hsmall,hnear⟩ := e
  obtain ⟨_,hrank',hsmall',hnear'⟩ := e'
  exact ⟨_,hrank.mul_sub_mul hrank',(hsmall.mul hsmall').mono (by linarith),
    (hnear.symm.mul_precision hnear'.symm hsmall hsmall' hv).symm⟩

end Link
end Link

section PermMat
variable {α β γ R : Type*}

/-- Matrix moving columns. -/
def permMat (R : Type*) [Zero R] [One R] (e : α ≃ β) : Matrix β α R :=
  Matrix.of fun i j => if e j = i then 1 else 0

lemma permMat_apply [Zero R] [One R] [DecidableEq β] (e : α ≃ β) (i j) :
    permMat R e i j = if e j = i then 1 else 0 := by
  by_cases h : e j = i <;> simp [permMat,h]

set_option backward.isDefEq.respectTransparency false in
lemma permMat_trans [Semiring R] [Fintype β] (e : α ≃ β) (f : β ≃ γ) :
    permMat R (e.trans f) = permMat R f * permMat R e := by
  ext
  simp [permMat, Matrix.mul_apply, mul_ite]

lemma small_permMat [NormedField R] (e : α ≃ β) : MatSmall 0 (permMat R e) := by
  intro i j
  rw [permMat_apply]
  split <;> simp

end PermMat

namespace Race
variable {G : Ground p} {J : Type} [DecidableEq J] [Fintype J] {L : Levels} {s : ℕ}
  (R : Race G J L s)

abbrev Sheet (x : G.V) := R.A.Fiber G.emb (G.pt x)

lemma card_sheet (x) : Fintype.card (R.Sheet x) = R.A.deg :=
  R.A.card_fiber (G.regular x)

abbrev State (x) := Wire (R.Sheet x) R.Y (L.jets s)

abbrev Mat (x y) := Matrix (R.State y) (R.State x) qbar

/-- Port count, independent of vertex. -/
def count : ℝ := R.A.deg * (Fintype.card R.Y : ℝ) * (L.jets s : ℝ)

lemma count_nonneg : 0 ≤ R.count := by unfold count; positivity

lemma card_state (x) : (Fintype.card (R.State x) : ℝ) = R.count := by
  simp only [State, Wire, Fintype.card_prod, Fintype.card_fin, card_sheet, Nat.cast_mul, count]

/-- Slack for products. -/
def Slack (ε : ℝ) : Prop :=
  0 ≤ ε ∧ Real.log R.count + 2 ≤ ε * L.u s

lemma Slack.mono {R : Race G J L s} {ε ε'} (h : R.Slack ε) (he : ε ≤ ε') : R.Slack ε' :=
  ⟨h.1.trans he, h.2.trans (mul_le_mul_of_nonneg_right he (L.u_nonneg _))⟩

variable (T : Track G J) {x y z : G.V}

/-- Match in the complex embedding (lifts of the path). -/
def complexEquiv {σ} (h : G.Arch σ) (γ : πpath (G.z x) (G.z y)) :
    R.Sheet x ≃ R.Sheet y :=
  Cover.stepPerm R.hc h.emb (h.pt x) (h.pt y) γ

/-- Match across the disk in the indicated finite embedding. -/
def diskEquiv {σ} (h : G.FinitePlace σ) (x y) : R.Sheet x ≃ R.Sheet y :=
  (R.connect h x y).equiv

/-- Path matrix. -/
def archTensor {σ} (h : G.Arch σ) (γ : πpath (G.z x) (G.z y)) :=
  permMat ℂ (R.complexEquiv h γ) ⊗ₖ R.amp.rep (T.c.T γ)

/-- Disk ideal. -/
def diskIdeal {σ} (h : G.FinitePlace σ) (x y) :
    Matrix (R.State y) (R.State x) ℂ_[p] :=
  (permMat ℂ_[p] (R.diskEquiv h x y) ⊗ₖ R.amp.rep (T.B x y)) ⊗ₖ 1

/-- Short path tensors. -/
def carriers {σ} (h : G.Arch σ) (x y) (ε : ℝ) :=
  {M | ∃ (γ : πpath (G.z x) (G.z y)) (n : ℕ), (n : ℝ) ≤ ε * s^401 ∧
    Short s n γ ∧ M = R.archTensor T h γ}

/-- Commutant of all register-series matrices at a finite place. -/
def Central (σ : qbar →+* ℂ_[p]) (M : Matrix R.Y R.Y ℂ_[p]) : Prop :=
  ∀ x,
    Commute (M.map PowerSeries.C) (R.amp.rep ((T.H x).map (PowerSeries.map σ))) ∧
    Commute (M.map PowerSeries.C) (R.amp.rep ((T.I x).map (PowerSeries.map σ)))

def Linked {K : Type} [NormedField K] (ε v : ℝ) (A B : Matrix (R.State y) (R.State x) K) :=
  Link (ε * R.count) (ε * L.u s) (2*v) A B

/-- Height and archimedean localization conditions. -/
structure OK (d : ℕ) (ε : ℝ) (A : R.Mat x y) : Prop where
  height : SmallHeight (ε * L.cost s d) A
  loc {σ} (h : G.Arch σ) :
    ∃ B ∈ allowed _ _ (R.carriers T h x y ε), R.Linked ε (L.loc s) (A.map σ) B

/-- Conditions along a reference path. -/
structure Good (d : ℕ) (ε : ℝ) (γ : πpath (G.z x) (G.z y)) (A : R.Mat x y) : Prop
    extends R.OK T d ε A where
  ref : R.Linked ε (L.u s) (A.map qbar.val.toRingHom) (R.archTensor T G.arch γ ⊗ₖ 1)
  disk {σ} (h : G.FinitePlace σ) :
    R.Linked ε (L.acc s d) (A.map σ) (R.diskIdeal T h x y)
  central {σ M} (hc : R.Central T σ M) :
    acts _ _ M * A.map σ = A.map σ * acts _ _ M


lemma complexEquiv_trans {σ} (h : G.Arch σ) (γ : πpath (G.z x) (G.z y))
    (δ : πpath (G.z y) (G.z z)) :
    R.complexEquiv h (γ.trans δ) = (R.complexEquiv h γ).trans (R.complexEquiv h δ) := by
  ext i : 1
  simp [complexEquiv, Cover.stepPerm]
  exact R.hc.monodromy_trans_apply γ δ _

lemma diskEquiv_trans {σ} (h : G.FinitePlace σ) (x y z) :
    R.diskEquiv h x z = (R.diskEquiv h x y).trans (R.diskEquiv h y z) :=
  ((R.connect h x y).equiv_trans (R.connect h y z)).symm

lemma diskEquiv_self {σ} (h : G.FinitePlace σ) (x) :
    R.diskEquiv h x x = .refl _ :=
  (R.connect h x x).equiv_self

lemma diskEquiv_symm {σ} (h : G.FinitePlace σ) (x y) :
    (R.diskEquiv h x y).symm = R.diskEquiv h y x :=
  (R.connect h x y).equiv_symm

lemma archTensor_trans {σ} (h : G.Arch σ) (γ : πpath (G.z x) (G.z y))
    (δ : πpath (G.z y) (G.z z)) :
    R.archTensor T h (γ.trans δ) = R.archTensor T h δ * R.archTensor T h γ := by
  simp only [archTensor,complexEquiv_trans,System.trans,permMat_trans,map_mul,Matrix.mul_kronecker_mul]

lemma diskIdeal_trans {σ} (h : G.FinitePlace σ) (x y z) :
    R.diskIdeal T h x z = R.diskIdeal T h y z * R.diskIdeal T h x y := by
  rw [diskIdeal, diskEquiv_trans _ _ _ y, ← T.trans x y, map_mul, permMat_trans,
    diskIdeal, diskIdeal, ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.mul_kronecker_mul]

variable {R T} {a b c ε v : ℝ}

lemma carriers_mul {σ} {h : G.Arch σ} {A B}
    (hA : A ∈ R.carriers T h y z a) (hB : B ∈ R.carriers T h x y b)
    (he : a+b ≤ ε) :
    A * B ∈ R.carriers T h x z ε := by
  obtain ⟨δ,n,hn,path,rfl⟩ := hA
  obtain ⟨γ,m,hm,path',rfl⟩ := hB
  refine ⟨γ.trans δ,m+n,?_,path'.trans path,(archTensor_trans ..).symm⟩
  rw [Nat.cast_add, add_comm]
  exact (add_le_add hn hm).trans (by rw [← add_mul]; gcongr)

lemma log_count_nonneg (R : Race G J L s) : 0 ≤ Real.log R.count := by
  unfold count
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  exact Real.log_natCast_nonneg _

section
variable {K : Type} [NormedField K] {A B : Matrix (R.State y) (R.State x) K}

lemma Linked.mono (h : R.Linked a v A B) (he : a ≤ ε) : R.Linked ε v A B :=
  Link.mono h (mul_le_mul_of_nonneg_right he R.count_nonneg)
    (mul_le_mul_of_nonneg_right he (L.u_nonneg _)) le_rfl

lemma Linked.near (h : R.Linked ε v A B) (he : ε ≤ 1) (hv : L.u s ≤ v) :
    Near (2*ε * R.count) (-v) A B :=
  (Link.near h).mono (by rw [two_mul,add_mul])
    (by linarith [mul_le_of_le_one_left (L.u_nonneg s) he])

lemma Linked.diag (h : R.Linked a v A B) (hv : 0 ≤ v) (hc : R.Slack c) (v' : ℝ) :
    R.Linked (a+c) v' A A :=
  (Link.diag h (by positivity) _).mono
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc.1) R.count_nonneg)
    (by linarith [hc.2, R.log_count_nonneg]) le_rfl

lemma Linked.mul {C D : Matrix (R.State x) (R.State z) K}
    (h : R.Linked a v A B) (h' : R.Linked b v C D) (hv : 0 ≤ v) (hc : R.Slack c) :
    R.Linked (a+b+c) v (A*C) (B*D) :=
  (Link.mul h h' (by positivity)).mono
    (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc.1) R.count_nonneg)
    (by rw [card_state]; linarith [hc.2]) le_rfl

end

variable {A : R.Mat y z} {B : R.Mat x y} {d : ℕ}

lemma OK.raise (h : R.OK T d a A) (ha : 0 ≤ a) (hs : 1 ≤ s) {d'} (hd : d ≤ d') :
    R.OK T d' a A where
  height := h.height.mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hs) (by omega)) ha)
  loc := h.loc

lemma OK.mul (h : R.OK T d a A) (h' : R.OK T d b B) (hs : 1 ≤ s) (hc : R.Slack c) :
    R.OK T d (a+b+c) (A*B) where
  height := (h.height.mul h'.height).mono (by
    rw [card_state]
    linarith [hc.2, mul_le_mul_of_nonneg_left (L.u_le_cost s d hs) hc.1])
  loc hσ := by
    rw [Matrix.map_mul]
    obtain ⟨_,hm,hl⟩ := h.loc hσ
    obtain ⟨_,hm',hl'⟩ := h'.loc hσ
    exact ⟨_, allowed_mul (fun _ hu _ hv => carriers_mul hu hv
      (le_add_of_nonneg_right hc.1)) hm hm', hl.mul hl' (L.loc_nonneg _) hc⟩

lemma Good.mul {γ : πpath (G.z y) (G.z z)} {δ : πpath (G.z x) (G.z y)}
    (h : R.Good T d a γ A) (h' : R.Good T d b δ B) (hs : 1 ≤ s) (hc : R.Slack c) :
    R.Good T d (a+b+c) (δ.trans γ) (A*B) where
  toOK := h.toOK.mul h'.toOK hs hc
  ref := by
    have e := h.ref.mul h'.ref (L.u_nonneg _) hc
    rw [← Matrix.map_mul, ← Matrix.mul_kronecker_mul, one_mul, ← archTensor_trans] at e
    exact e
  disk hσ := by
    rw [Matrix.map_mul,diskIdeal_trans _ _ _ x y]
    exact (h.disk hσ).mul (h'.disk hσ) (L.acc_nonneg ..) hc
  central hm := by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, h.central hm, Matrix.mul_assoc, h'.central hm,
      ← Matrix.mul_assoc]

end Race

def Levels.overhead (L : Levels) (s : ℕ) (n : ℝ) : ℝ :=
  Real.log ((s : ℝ)^L.e) + s^L.a + Real.log n

variable {G : Ground p} {J : Type} [DecidableEq J] [Fintype J] {L : Levels} {s : ℕ}

lemma Race.log_bound (R : Race G J L s) {m : ℕ} {n : ℝ} (hm : 0 < m) (hn : m ≤ n) :
    Real.log ((R.A.deg : ℝ) * Fintype.card R.Y * m) ≤ L.overhead s n := by
  have hd := R.deg_pos
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  exact add_le_add (add_le_add
    (Real.log_le_log (by positivity) (by exact_mod_cast R.size))
    (by simpa [Levels.degree] using Real.log_le_log (by positivity) R.amp.card))
    (Real.log_le_log (by positivity) hn)

lemma Race.log_wire (R : Race G J L s) (x) {m : ℕ} {n : ℝ} (hm : 0 < m) (hn : m ≤ n) :
    Real.log (Fintype.card (Wire (R.Sheet x) R.Y m)) ≤ L.overhead s n := by
  simpa [Wire,R.card_sheet] using R.log_bound hm hn

open Filter
open scoped PowerGrade

lemma eventually_slack (G : Ground p) (J : Type) [DecidableEq J] [Fintype J] (L : Levels)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in atTop, ∀ R : Race G J L s, R.Slack ε := by
  have : ∀ᶠ s in atTop, L.overhead s ((s : ℝ)^L.b) + 2 ≤ ε * L.u s := by
    have := L.wide
    have := L.epos
    unfold Levels.overhead Levels.u
    power_grade
  filter_upwards [this, eventually_gt_atTop 0] with s h hs R
  exact ⟨he.le, (add_le_add_left (R.log_bound (pow_pos hs L.b) (by simp)) _).trans h⟩

/-- Goal along a path: at each offset, arbitrarily small slack for wires,
asymptotically, uniformly in race data. -/
def Wired (T : Track G J) (L : Levels) {x y : G.V} (γ : πpath (G.z x) (G.z y)) : Prop :=
  ∀ d ≤ 4, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ᶠ s in atTop, ∀ R : Race G J L s, ∃ A, R.Good T d ε γ A

lemma Wired.trans {T : Track G J} {x y z : G.V} {γ : πpath (G.z x) (G.z y)}
    {δ : πpath (G.z y) (G.z z)}
    (h : Wired T L γ) (k : Wired T L δ) : Wired T L (γ.trans δ) := by
  intro d hd ε he he'
  have h₁ : 0 < ε/3 := by positivity
  have h₂ : ε/3 ≤ 1 := by linarith
  filter_upwards [h _ hd _ h₁ h₂, k _ hd _ h₁ h₂, eventually_slack G J L h₁,
    eventually_ge_atTop 1] with s h k hc hs R
  obtain ⟨_,h⟩ := h R
  obtain ⟨_,k⟩ := k R
  rw [show ε = ε/3 + ε/3 + ε/3 by ring]
  exact ⟨_, k.mul h hs (hc R)⟩

end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
