module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Realization
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.FourthMoment
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Intertwining products of matrix actions

Pushing gates through the wiring identifications of classically- and
quantum-labelled registers gives the coherence identities for their
displacements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Pattern

open Presentation Circuit Alphabet ComplexGL

variable {ι : Type} {w : ThermalScale ι}

def Intertwines {X Y : ThermalReg w} (t : X ⇝ Y) (a : X ⇝ X) (b : Y ⇝ Y) : Prop :=
  t ⨟ b = a ⨟ t

namespace Intertwines

variable {X Y : ThermalReg w} {t : X ⇝ Y} {a : X ⇝ X} {b : Y ⇝ Y}

lemma of_perm {e : ∀ i, X i ≃ Y i} (ht : t = MatrixIso.perm e)
    (h : ∀ i p q, b.mat i (e i p) (e i q) = a.mat i p q) :
    Intertwines t a b := by
  subst t
  apply MatrixIso.ext
  funext i
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_perm, Equiv.mul_pmat, Equiv.pmat_mul]
  ext p q
  simpa using (h i ((e i).symm p) q)

variable {E : ThermalSystem w}

lemma act (h : Intertwines t a b) (x : E X) :
    run b (run t x) = run t (run a x) := by
  rw [← run_seq, h, run_seq]

lemma bill (h : Intertwines t a b) {x : E X} {y : E Y} (hy : y = run t x) :
    dist (run b y) y = dist (run a x) x := by
  rw [hy, h.act, dist_run]

end Intertwines

local macro "permutation_intertwiner" : tactic =>
  `(tactic|
    (apply Intertwines.of_perm
     · simp only [zip, embed, MatrixIso.perm_idG, MatrixIso.perm_swapG, MatrixIso.perm_assocG,
         MatrixIso.perm_invG, MatrixIso.perm_seq, MatrixIso.perm_par]
       rfl))

variable (P : Pattern w) (te : w.temp = w.eps) (E : ThermalSystem w)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
  {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]

lemma gate_embed (f : X ≃ Y) (g : Y → ComplexGL Q) :
    Intertwines (P.embed f ⨷ idG) (P.gateIso te (g ∘ f)) (P.gateIso te g) := by
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateIso_mat, gateMatrix_apply, gateMatrix_apply]
  simp [bleach_comp]

lemma gate_wire (f : Q ≃ R) (g : X → ComplexGL Q) :
    Intertwines (idG ⨷ P.embed f) (P.gateIso te g)
      (P.gateIso te (fun x => wire f (g x))) := by
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateIso_mat, gateMatrix_apply, gateMatrix_apply]
  simp [bleach_wire]

lemma gate_outer (X : Type) [Alphabet X] (g : Y → ComplexGL Q) :
    Intertwines (invG assocG ⨟ P.zip X Y ⨷ idG)
      (idG ⨷ P.gateIso te g) (P.gateIso te (fun z => g z.2)) := by
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    MatrixIso.mat_idG, gateIso_mat, gateMatrix_apply]
  simp [bleach_spectator', Matrix.one_apply, ite_and]
  split_ifs <;> rfl

lemma gate_inner (Y : Type) [Alphabet Y] (g : X → ComplexGL Q) :
    Intertwines (assocG ⨟ idG ⨷ swapG ⨟ invG assocG ⨟ P.zip X Y ⨷ idG)
      (P.gateIso te g ⨷ idG) (P.gateIso te (fun z => g z.1)) := by
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    MatrixIso.mat_idG, gateIso_mat, gateMatrix_apply]
  simp [bleach_spectator, Matrix.one_apply, ite_and]
  split_ifs <;> rfl

lemma gate_duo (g : X → ComplexGL Q) (h : Y → ComplexGL R) :
    Intertwines
      (assocG ⨟ idG ⨷ (invG assocG ⨟ swapG ⨷ idG ⨟ assocG) ⨟
        invG assocG ⨟ P.zip X Y ⨷ P.zip Q R)
      (P.gateIso te g ⨷ P.gateIso te h)
      (P.gateIso te (fun z => (g z.1).kronecker (h z.2))) := by
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    gateIso_mat, gateIso_mat, gateMatrix_apply, gateMatrix_apply]
  simp [bleach_kron, Matrix.kroneckerMap_apply, bleach_spectator, bleach_spectator',
    Finset.prod_mul_distrib, ite_and]
  split_ifs <;> rfl

omit [Fintype Q] in
lemma prod_ident (i : ι) (p q : P.block Q i) :
    ∏ j, (1 : Matrix Q Q ℂ) (p j) (q j) = (1 : Matrix (P.block Q i) _ ℂ) p q := by
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one]
  split_ifs with h he he <;> try rfl
  · exact (he (funext fun j => h j (Finset.mem_univ _))).elim
  · exact (h (fun _ _ => congrFun he _)).elim

lemma gate_post (R : Type) [Alphabet R] [Fintype R] [DecidableEq R] (g : X → ComplexGL Q) :
    Intertwines (assocG ⨟ idG ⨷ P.zip Q R)
      (P.gateIso te g ⨷ idG) (P.gateIso te (fun x => (g x).kronecker 1)) := by
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    gateIso_mat, MatrixIso.mat_idG, gateMatrix_apply]
  simp [bleach_kron, Matrix.kroneckerMap_apply, show (fun _ : X => (1 : ComplexGL R)) = 1 from rfl,
    bleach_one, Finset.prod_mul_distrib, prod_ident]

lemma gate_pre (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q] (g : X → ComplexGL R) :
    Intertwines (assocG ⨟ idG ⨷ (swapG ⨟ P.zip Q R))
      (P.gateIso te g ⨷ idG)
      (P.gateIso te (fun x => (1 : ComplexGL Q).kronecker (g x))) := by
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    gateIso_mat, MatrixIso.mat_idG, gateMatrix_apply]
  rw [mul_comm]
  simp [bleach_kron, Matrix.kroneckerMap_apply, show (fun _ : X => (1 : ComplexGL Q)) = 1 from rfl,
    bleach_one, Finset.prod_mul_distrib, prod_ident]

lemma exists_replug {A B : ThermalReg w} (a : A ⇝ A) (e : ∀ i, B i ≃ A i) :
    ∃ b : B ⇝ B, ∀ i p q, b.mat i p q = a.mat i (e i p) (e i q) := by
  use MatrixIso.perm e ⨟ a ⨟ MatrixIso.perm (fun i => (e i).symm)
  intro i p q
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_perm, MatrixIso.mat_perm,
    Equiv.pmat_mul, Equiv.mul_pmat]
  simp

def unbox (Q : Type) [Alphabet Q] (i : ι) :
    P.block Q i ≃ P.screenReg Unit Q i where
  toFun q := ((fun _ => ()), q)
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := rfl

def ReelIso (g : ComplexGL Q) (d : P.block Q ⇝ P.block Q) : Prop :=
  ∀ i p q, d.mat i p q = ∏ j, g.val (p j) (q j)

include te in
lemma reelIso_exists (g : ComplexGL Q) (h : g.val.det = 1) : ∃ d, P.ReelIso g d := by
  obtain ⟨d,hd⟩ := exists_replug (P.gateIso te (fun _ : Unit => g)) (P.unbox Q)
  use d
  intro i p q
  rw [hd, gateIso_mat, gateMatrix_apply, ite_eq_left (by rfl)]
  exact Finset.prod_congr rfl fun j _ => by
    rw [bleach_single _ (fun _ => h)]
    rfl

lemma gate_byKey (f : X → Equiv.Perm Q) :
    Intertwines (P.zip X Q) (P.gateIso te (fun x => perm (f x)))
      (P.embed (byKey f)) := by
  permutation_intertwiner
  intro i p q
  rw [embed, MatrixIso.mat_perm, Equiv.pmat_apply', gateIso_mat, gateMatrix_apply]
  have e : P.zipEquiv X Q i p = P.embedEquiv (byKey f) i (P.zipEquiv X Q i q) ↔
      p.1 = q.1 ∧ ∀ j, p.2 j = f (p.1 j) (q.2 j) := by
    constructor
    · intro h
      have h' : ∀ j, (p.1 j, p.2 j) = (q.1 j, f (q.1 j) (q.2 j)) := congrFun h
      simp only [Prod.mk.injEq] at h'
      exact ⟨funext (fun j => (h' j).1), fun j => (by rw [(h' j).1]; exact (h' j).2)⟩
    · rintro ⟨h₁,h₂⟩
      apply P.block_ext
      intro j
      simp [h₂ j,h₁]
  simp only [bleach_uni (fun x => perm (f x)) (fun x => Uni.perm _),
    perm_apply]
  simp only [Finset.prod_ite_zero, Finset.prod_const_one]
  split_ifs with h h₁ h₂ h₁ h₂ <;> try rfl
  · exact (h₂ (fun j _ => (e.mp h).2 j)).elim
  · exact (h₁ (e.mp h).1).elim
  · exact (h (e.mpr ⟨h₁, fun j => h₂ j (Finset.mem_univ _)⟩)).elim

lemma gate_stereo (X : Type) [Alphabet X] (g : ComplexGL (Q × R)) (h : g.val.det = 1) :
    ∃ d : P.block Q ◇ P.block R ⇝ P.block Q ◇ P.block R,
      (∀ i p q, d.mat i p q = ∏ j, g.val (p.1 j, p.2 j) (q.1 j, q.2 j)) ∧
      Intertwines (idG ⨷ P.zip Q R) (idG ⨷ d)
        (P.gateIso te (fun _ : X => g)) := by
  obtain ⟨a,ha⟩ := P.reelIso_exists te g h
  obtain ⟨d,hd⟩ := exists_replug (B := P.block Q ◇ P.block R) a (P.zipEquiv Q R)
  refine ⟨d, fun i p q => (hd i p q).trans (ha ..), ?_⟩
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    MatrixIso.mat_idG, hd, ha]
  simp [bleach_single (fun _ : X => g) (fun _ => h), Matrix.one_apply]

end Pattern

/-! ## ThermalSystem scale statements, before the ancient limit -/

/-- Packaged inputs. -/
structure MatrixAction.Construction where
  ι : Type
  w : Presentation.ThermalScale ι
  E : ThermalSystem w
  P : Pattern w
  C : ℝ
  B : Broadcast
  A : StateSpace
  te : w.temp = w.eps
  flame : E.TwoTempBound C
  ctrl : E.UnitCtrl
  dial : Presentation.MatrixIso.DiagonalLaw E
  gauge : Disk.Gauge E
  tr : Transmission E P B A

namespace MatrixAction.Construction

open Presentation Circuit ComplexGL Alphabet CAT Filter
open scoped Topology

variable (D : Construction)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
  {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]

abbrev Rack (X Q : Type) [Alphabet X] [Alphabet Q] :=
  D.E (D.P.block X ◇ D.P.block Q)

def gate (g : X → ComplexGL Q) := D.P.gateIso D.te g

def amp := √(Real.log D.P.k)
lemma amp_pos : 0 < D.amp := Real.sqrt_pos_of_pos D.P.log_pos
lemma amp_sq : D.amp ^ 2 = Real.log D.P.k := Real.sq_sqrt D.P.log_pos.le

def imageOf (Q : Type) [Alphabet Q] (x : D.E (D.P.block X)) (t : ℝ) : D.Rack X Q :=
  x ⊠ D.P.ghz D.E Q t t

def invoice (x : D.E (D.P.block X)) (t : ℝ) (g : X → ComplexGL Q) : ℝ :=
  dist (run (D.gate g) (D.imageOf Q x t)) (D.imageOf Q x t) * D.amp

lemma invoice_embed (f : X ≃ Y) (x : D.E (D.P.block X)) (t : ℝ) (g : Y → ComplexGL Q) :
    D.invoice (run (D.P.embed f) x) t g = D.invoice x t (g ∘ f) := by
  apply congrArg (· * D.amp)
  exact (D.P.gate_embed D.te f g).bill (by rw [imageOf, imageOf, run_par, run_id])

lemma invoice_wire (f : Q ≃ R) (x : D.E (D.P.block X)) (t : ℝ) (g : X → ComplexGL Q) :
    D.invoice x t (fun p => wire f (g p)) = D.invoice x t g := by
  apply congrArg (· * D.amp)
  exact (D.P.gate_wire D.te f g).bill (by
    rw [imageOf, imageOf, run_par, run_id, D.P.run_embed_ghz _ _ le_rfl])

lemma invoice_spectator (x : D.E (D.P.block X)) (y : D.E (D.P.block Y)) (t : ℝ)
    (g : X → ComplexGL Q) :
    D.invoice (run (D.P.zip X Y) (x ⊠ y)) t (fun p => g p.1) = D.invoice x t g := by
  apply congrArg (· * D.amp)
  unfold gate
  rw [(D.P.gate_inner D.te Y g).bill (x := D.imageOf Q x t ⊠ y), run_par, run_id,
    dist_pack_right]
  unfold imageOf
  rw [run_seq, run_assoc, run_seq, run_par, run_id, run_swap, run_seq, run_inv_assoc,
    run_par, run_id]

lemma invoice_duo (x : D.E (D.P.block X)) (y : D.E (D.P.block Y)) (t : ℝ)
    (g : X → ComplexGL Q) (h : Y → ComplexGL R) :
    D.invoice (run (D.P.zip X Y) (x ⊠ y)) t (fun p => (g p.1).kronecker (h p.2)) ^ 2 =
      D.invoice x t g ^ 2 + D.invoice y t h ^ 2 := by
  simp only [invoice,gate,mul_pow]
  rw [(D.P.gate_duo D.te g h).bill (x := D.imageOf Q x t ⊠ D.imageOf R y t), run_par,
    sq_pack, add_mul]
  unfold imageOf
  rw [run_seq, run_assoc, run_seq, run_par, run_id, run_seq, run_seq, run_inv_assoc, run_seq,
    run_par, run_id, run_swap, run_assoc, run_inv_assoc, run_par,
    D.P.ghz_prod D.E Q R le_rfl]

private lemma frame_comm {R : Type*} [GateSystem R] [Coherent R]
    {X Y Z Q : R} (p : X ◇ Y ⇝ Z) (b : X ⇝ X) (c : Y ◇ Q ⇝ Y ◇ Q)
    (a : Z ◇ Q ⇝ Z ◇ Q)
    (h : (invG assocG ⨟ p ⨷ idG) ⨟ a = (idG ⨷ c) ⨟ (invG assocG ⨟ p ⨷ idG)) :
    let t := (invG p ⨟ b ⨷ idG ⨟ p) ⨷ (idG : Q ⇝ Q)
    t ⨟ a = a ⨟ t := by
  intro t
  rw [← inv_seq_self_cancel (invG assocG ⨟ p ⨷ idG) a, h]
  unfold t
  circuit

lemma invoice_flick (b : D.P.block X ⇝ D.P.block X)
    (x : D.E (D.P.block (X × Y))) (t : ℝ) (g : Y → ComplexGL Q) :
    D.invoice (run (invG (D.P.zip X Y) ⨟ b ⨷ idG ⨟ D.P.zip X Y) x) t (fun p => g p.2) =
      D.invoice x t (fun p => g p.2) := by
  apply congrArg (· * D.amp)
  apply Pattern.Intertwines.bill (frame_comm _ b _ _ (D.P.gate_outer D.te X g))
  rw [imageOf, imageOf, run_par, run_id]

lemma wMap_snoc {R : Type*} [GateSystem R] {X : R → Type*} [Wires X] [∀ A, MetricSpace (X A)]
    [IsometricGates X] [∀ A, WSpace (X A)] [PreservesInterpolation X] {A B : R} (y : X B) :
    WMap (fun x : X A => x ⊠ y) where
  continuous := (isometry_pack_right _).continuous
  map u v h := by
    simpa only [wCenter_const] using PreservesInterpolation.wMap_pack.map u (ContinuousMap.const _ y) v h

section Caddy

variable (R : Type) [Alphabet R]

def caddy (x : D.Rack X Q) (t : ℝ) : D.Rack X (Q × R) :=
  run (assocG ⨟ idG ⨷ D.P.zip Q R) (x ⊠ D.P.ghz D.E R t t)

omit [Fintype Q] [DecidableEq Q] in
lemma isometry_caddy (t : ℝ) :
    Isometry (fun x : D.Rack X Q => D.caddy R x t) :=
  (isometry_run _).comp (isometry_pack_right _)

omit [Fintype Q] [DecidableEq Q] in
lemma dist_caddy_sq (x y : D.Rack X Q) (u t : ℝ) :
    (dist (D.caddy R x u) (D.caddy R y t) * D.amp) ^ 2 =
      (dist x y * D.amp) ^ 2 + 2 * (u-t)^2 * width R := by
  rw [caddy,caddy,dist_run,mul_pow,mul_pow,amp_sq,sq_pack,add_mul,
    D.P.dist_ghz_sq D.E R le_rfl le_rfl]
  ring

omit [Fintype Q] [DecidableEq Q] in
lemma wMap_caddy (t : ℝ) :
    WMap (fun x : D.Rack X Q => D.caddy R x t) :=
  (PreservesInterpolation.wMap_run _).comp (wMap_snoc _)

lemma caddy_imageOf (Q : Type) [Alphabet Q] (x : D.E (D.P.block X)) (t : ℝ) :
    D.caddy R (D.imageOf Q x t) t = D.imageOf (Q × R) x t := by
  rw [caddy,imageOf,imageOf,run_seq,run_assoc,run_par,run_id,D.P.ghz_prod _ _ _ le_rfl]

variable [Fintype R] [DecidableEq R]

lemma caddy_run (x : D.Rack X Q) (t : ℝ) (g : X → ComplexGL Q) :
    D.caddy R (run (D.gate g) x) t =
      run (D.gate (fun p => (g p).kronecker 1)) (D.caddy R x t) := by
  unfold gate caddy
  rw [(D.P.gate_post D.te R g).act, run_par, run_id]

end Caddy

lemma charge_right (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x : D.E (D.P.block X)) (u t : ℝ) (g : X → ComplexGL R) :
    let b := D.caddy R (D.imageOf Q x u) t
    dist (run (D.gate (fun p => (1 : ComplexGL Q).kronecker (g p))) b) b * D.amp =
      D.invoice x t g := by
  dsimp only [invoice,gate,imageOf,caddy]
  rw [(D.P.gate_pre D.te Q g).bill (x := D.imageOf R x t ⊠ D.P.ghz D.E Q u u),
    run_par, run_id, dist_pack_right, imageOf]
  rw [imageOf, run_seq, run_assoc, run_par, run_seq, run_assoc, run_par, run_seq, run_swap]

lemma charge_flame
    (x : D.E (D.P.block X))
    {u t : ℝ} (hu : |u| ≤ 2) (ht : |t| ≤ 2)
    {a : ℝ} (ha : 0 ≤ a)
    {p q : Quart} {i j : Fin 2} (hp : p ≠ q) (hi : i ≠ j) :
    let h : (p,i) ≠ (q,j) := fun e => hp (congrArg Prod.fst e)
    let g := additive h (Real.exp (-a * D.P.k))
    let b := D.caddy (Fin 2) (D.imageOf Quart x u) t
    dist (run (D.gate (fun _ => g)) b) b * D.amp ≤ D.C * Real.exp (-a / D.C) := by
  intro h g b
  have hg : g.val.det = 1 := Matrix.det_transvection_of_ne _ _ h _
  obtain ⟨d,hd,hg⟩ := D.P.gate_stereo D.te X g hg
  unfold b caddy imageOf gate
  rw [run_seq, run_assoc, hg.act, dist_run, run_par, run_id, dist_pack_left]
  exact D.flame.bound D.te D.P hu ht ha hp hi d hd

section Origin

lemma phaseInvariant (X Q : Type) [Alphabet X] [Alphabet Q] {s t : ℝ} (h : s ≤ t) :
    MatrixIso.PhaseInvariant (D.imageOf Q (D.P.ghz D.E X s t) t) := by
  intro f hf
  apply D.ctrl (D.P.warm_block X) (D.P.warm_block Q) (D.P.kmul h) le_rfl
  · intro i
    rw [MatrixIso.mat_phase]
    exact mul_eq_one_comm.mp (MatrixIso.phase_rot _ f hf i)
  · intro i p q h
    rw [MatrixIso.mat_phase]
    exact Matrix.diagonal_apply_ne _ (fun e => h (congrArg Prod.fst e))

lemma gate_uni {s t : ℝ} (h : s ≤ t) {g : X → ComplexGL Q} (hg : ∀ p, Uni (g p)) :
    run (D.gate g) (D.imageOf Q (D.P.ghz D.E X s t) t) =
      D.imageOf Q (D.P.ghz D.E X s t) t := by
  apply D.ctrl (D.P.warm_block X) (D.P.warm_block Q) (D.P.kmul h) le_rfl
  · intro i
    rw [gate,D.P.gateIso_mat]
    exact (D.P.gateMatrix_uni g hg i).1
  · intro i p q h
    rw [gate,D.P.gateIso_mat,D.P.gateMatrix_apply,ite_eq_right h]

lemma run_gate_mul (g h : X → ComplexGL Q) (x : D.Rack X Q) :
    run (D.gate (g*h)) x = run (D.gate g) (run (D.gate h) x) := by
  rw [gate,D.P.gateIso_mul,run_seq,gate,gate]

lemma invoice_wave [Fintype X] {s t : ℝ} (h : s ≤ t) (d : X → Q → ℂ) :
    D.invoice (D.P.ghz D.E X s t) t (fun p => wave (d p)) ^ 2 =
      driftSq D.P.k (fun p q => (d p q).re) := by
  let f p q := (d p q).re
  let u p := wave (fun q => d p q - f p q)
  have hu (p) : Uni (u p) := Uni.wave (by intro q; simp [f])
  have e : (fun p => wave (d p)) = (fun p => wave (fun q => f p q)) * u := by
    funext p
    rw [Pi.mul_apply]
    unfold u
    rw [← wave_add]
    congr 1
    funext q
    simp
  rw [e,invoice,run_gate_mul,D.gate_uni h hu,gate,D.P.gateIso_dial,mul_pow,amp_sq,dist_comm]
  rw [← D.P.drift_eq f]
  congr 1
  exact tendsto_nhds_unique
    (D.dial (D.phaseInvariant X Q h) _ (D.P.gateScore_fourth_bdd D.te f))
    (D.P.gateScore_second D.te f)

lemma invoice_bound (g : X → ComplexGL Q) :
    ∃ C, ∀ {s t : ℝ}, s ≤ t → D.invoice (D.P.ghz D.E X s t) t g ≤ C := by
  let := Fintype.ofFinite X
  let u p := stageLeft (g p)
  let v p := stageRight (g p)
  let f p q := (pitch (g p) q : ℂ)
  let a p := wave (f p)
  refine ⟨√(driftSq D.P.k (fun p q => (f p q).re)), ?_⟩
  intro s t h
  apply Real.le_sqrt_of_sq_le
  apply le_of_eq
  rw [← D.invoice_wave h f]
  congr 1
  have hu (p) : Uni (u p) := uni_stageLeft _
  have hv (p) : Uni (v p) := uni_stageRight _
  conv_lhs => rw [show g = u * a * v from funext fun p => svd _]
  rw [invoice,run_gate_mul,D.gate_uni h hv,run_gate_mul]
  conv_rhs =>
    rw [invoice, ← dist_run (D.gate u)]
    rw [D.gate_uni h hu]

end Origin

end MatrixAction.Construction
end OAI.NumberTheory.Transcendence.Schanuel
