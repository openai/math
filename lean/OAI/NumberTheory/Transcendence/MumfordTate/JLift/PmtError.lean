module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PmtExponential
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.H1Statement
public import Mathlib.LinearAlgebra.Matrix.Vec


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Pmt

namespace Error

open Arith.Local Deep
open scoped Matrix Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

section
variable {G R S : Type} [Group G] [CommRing R] [CommRing S]

def Ad (W : G →* Matrix n n R) : G →* Matrix (n × n) (n × n) R where
  toFun g := (W g⁻¹)ᵀ ⊗ₖ W g
  map_one' := by rw [inv_one, map_one, Matrix.transpose_one, Matrix.one_kronecker_one]
  map_mul' _ _ := by rw [mul_inv_rev, map_mul, map_mul, Matrix.transpose_mul, Matrix.mul_kronecker_mul]

lemma Ad_cont [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace R] [ContinuousMul R]
    (W : G →* Matrix n n R) (hc : Continuous W) : Continuous (Ad W) :=
  continuous_matrix fun _ _ =>
    ((hc.comp continuous_inv).matrix_elem _ _).mul (hc.matrix_elem _ _)

lemma Ad_one (W : G →* Matrix n n R) (g) (h : W g = 1) : Ad W g = 1 := by
  have hi : W g⁻¹ = 1 := by
    rw [← mul_one (W g⁻¹), ← h, ← map_mul, inv_mul_cancel, map_one, h]
  change (W g⁻¹)ᵀ ⊗ₖ W g = _
  rw [h, hi, Matrix.transpose_one, Matrix.one_kronecker_one]

lemma Ad_vec (W : G →* Matrix n n R) (g) (X : Matrix n n R) :
    Ad W g *ᵥ X.vec = (W g * X * W g⁻¹).vec := by
  change ((W g⁻¹)ᵀ ⊗ₖ W g) *ᵥ _ = _
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

lemma Ad_vec_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (W : G →* Matrix n n R) (g) (f : F) (X : Matrix n n S) :
    (Ad W g).map f *ᵥ X.vec = ((W g).map f * X * (W g⁻¹).map f).vec := by
  have e : (Ad W g).map f = ((W g⁻¹).map f)ᵀ ⊗ₖ (W g).map f :=
    Matrix.ext fun _ _ => map_mul f _ _
  rw [e, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

end

variable {p : ℕ} [Fact p.Prime] {M : Model p} {h : ℕ}
  {G : OpenSubgroup (GQp p)} {w : n → ℤ} {W : G →* Matrix n n (M.E h)}

structure Leading (w : n → ℤ) (W : G →* Matrix n n (M.E h)) (d : ℤ)
    (e : G → Matrix n n (M.C h)) : Prop where
  cont : Continuous e
  shift (g) : ShiftHomog w w d (e g)
  bal (g) : Balanced w w (e g)
  cocycle (g k) : e (g*k) = WC W g * (e k).map (onC M g.val) + e g * WC W k
  coboundary (i) : ∃ P : Matrix n n (BDPlus p), ∀ g : G, (e g).map (ev M i) =
    (WC W g).map (ev M i) * P.map (onD g.val) - P * (WC W g).map (ev M i)

variable {d : ℤ} {e : G → Matrix n n (M.C h)}

def zmat (W : G →* Matrix n n (M.E h)) (e : G → Matrix n n (M.C h)) (g : G) :=
  e g * WC W g⁻¹

lemma Ad_smul_vec (g : G) (X : Matrix n n (M.C h)) :
    (Ad W g).map (M.incl h) *ᵥ (g.val • X.vec) =
      (WC W g * X.map (onC M g.val) * WC W g⁻¹).vec :=
  Ad_vec_map W g (M.incl h) (X.map _)

lemma Leading.z_cocycle (he : Leading w W d e) (b : IsBase w W) (g k : G) :
    (zmat W e (g*k)).vec = (zmat W e g).vec +
      (Ad W g).map (M.incl h) *ᵥ (g.val • (zmat W e k).vec) := by
  rw [Ad_smul_vec, ← Matrix.vec_add]
  unfold zmat
  rw [Matrix.map_mul, b.fixedWC g, he.cocycle, add_mul, add_comm, mul_inv_rev,
    map_mul (WC W), mul_assoc (e g), ← mul_assoc (WC W k), ← map_mul, mul_inv_cancel, map_one,
    one_mul, ← mul_assoc (WC W g), ← mul_assoc]

lemma Leading.z_coboundary (he : Leading w W d e) (i : ZMod h) :
    ∃ v : n × n → BDPlus p, ∀ g : G,
      ((zmat W e g).map (ev M i)).vec =
        (Ad W g).map ((ev M i).comp (M.incl h)) *ᵥ (fun j => onD g.val (v j)) - v := by
  obtain ⟨P,hp⟩ := he.coboundary i
  refine ⟨P.vec, fun g => ?_⟩
  rw [show (fun j => onD g.val (P.vec j)) = (P.map (onD g.val)).vec from rfl, Ad_vec_map]
  unfold zmat
  rw [Matrix.map_mul, hp, sub_mul, mul_assoc P, ← Matrix.map_mul, ← map_mul,
    mul_inv_cancel, map_one, mm_one, mul_one, Matrix.vec_sub]
  rfl

variable [NeZero h]

lemma Leading.z_homogeneous (he : Leading w W d e) (b : IsBase w W) (g : G) (j : n × n) :
    M.Homogeneous d ((zmat W e g).vec j) := by
  have hs : ShiftHomog w w d (zmat W e g) := (he.shift g).mul_zero (b.blockC _)
  rw [← hs.part_eq]
  exact ((he.bal g).mul (b.balC _)).homogeneous_part d _ _

/-- Before projecting to the leading degree. -/
lemma Leading.raw (he : Leading w W d e) (h1 : H1.Theorem)
    (D : LogData p) (b : IsBase w W) (hd : 0 < d) :
    ∃ (x : Matrix n n (M.C h)) (N : Matrix n n (M.E h)),
      (∀ j k, M.Homogeneous d (x j k)) ∧
      (∀ g, Commute (W g) N) ∧
      (d ≠ h → N = 0) ∧
      ∀ g : G, e g = WC W g * x.map (onC M g.val) - x * WC W g +
        logTerm D N g.val * WC W g := by
  let : ContinuousInv G := inferInstanceAs (ContinuousInv G.toSubgroup)
  have cz : Continuous (zmat W e) := he.cont.mul (b.contC.comp continuous_inv)
  obtain ⟨x,v,hx,commute,hv,eq⟩ :=
    h1 M b.fixed (Ad W) (Ad_cont W b.cont) (fun g hg => Ad_one W g (b.ur g hg))
      D.κ D.ℓ D.cont D.fil D.act D.out hd (fun g => (zmat W e g).vec)
      (continuous_pi (fun _ => cz.matrix_elem _ _)) (he.z_homogeneous b)
      (he.z_cocycle b) he.z_coboundary
  obtain ⟨x,rfl⟩ := Matrix.vec_bijective.2 x
  obtain ⟨N,rfl⟩ := Matrix.vec_bijective.2 v
  refine ⟨x,N, fun j k => hx (k,j), fun g => ?_,
    fun hd => Matrix.vec_eq_zero_iff.mp (hv hd), fun g => ?_⟩
  · have c := commute g
    rw [Ad_vec, Matrix.vec_inj] at c
    show W g * N = N * W g
    nth_rw 2 [← c]
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  · have e1 : zmat W e g =
        WC W g * x.map (onC M g.val) * WC W g⁻¹ - x + logTerm D N g.val := by
      rw [← Matrix.vec_inj, eq, Ad_smul_vec, Matrix.vec_add, Matrix.vec_sub]
      rw [logTerm, LogData.delta, smul_assoc]
      rfl
    have e2 := congrArg (· * WC W g) e1
    dsimp only [zmat] at e2
    rwa [add_mul, sub_mul, mul_assoc, mul_assoc _ (WC W g⁻¹), ← map_mul,
      inv_mul_cancel, map_one, mul_one, mul_one] at e2

/-- Correcting a leading discrepancy. -/
theorem Leading.correct (he : Leading w W d e) (h1 : H1.Theorem)
    (D : LogData p) (b : IsBase w W) (hd : 0 < d) :
    ∃ (x : Matrix n n (M.C h)) (N : Matrix n n (M.E h)),
      ShiftHomog w w d x ∧ Balanced w w x ∧
      Mono w W N ∧ (d ≠ h → N = 0) ∧
      ∀ g : G, e g = WC W g * x.map (onC M g.val) - x * WC W g +
        logTerm D N g.val * WC W g := by
  obtain ⟨x,N,hx,hc,hN,eqn⟩ := he.raw h1 D b hd
  have hn (hne : d ≠ h) : shiftPart w w d N = 0 := by rw [hN hne, shiftPart_zero]
  refine ⟨shiftPart w w d x, shiftPart w w d N, shiftHomog_shiftPart, ?_,
    ⟨?_, fun g => ?_⟩, hn, fun g => ?_⟩
  · refine Balanced.of_homogeneous shiftHomog_shiftPart (fun j k => ?_)
    rw [shiftPart_apply]
    split
    · exact hx j k
    · exact .zero
  · by_cases hdh : d = h
    · rw [hdh]; exact shiftHomog_shiftPart
    · rw [hn hdh]; exact .zero
  · show W g * _ = _ * W g
    rw [← (b.block g).part_mul_left, ← (b.block g).part_mul_right, (hc g).eq]
  · rw [← (he.shift g).part_eq, eqn, shiftPart_add, shiftPart_sub,
      (b.blockC g).part_mul_left, (b.blockC g).part_mul_right, shiftPart_map,
      (b.blockC g).part_mul_right, logTerm, shiftPart_smul, shiftPart_map]
    rfl

end Error

namespace Normalize

open Arith.Local Deep

variable {n : Type} [Fintype n] [DecidableEq n]
  {p : ℕ} [Fact p.Prime] {M : Model p} {h : ℕ}
  {G : OpenSubgroup (GQp p)} {w : n → ℤ}
  {W : G →* Matrix n n (M.E h)}
  {T U : G → Matrix n n (M.C h)} {S : Matrix n n (M.C h)}

def error (T U : G → Matrix n n (M.C h)) (S : Matrix n n (M.C h)) (g : G) :=
  T g * S.map (onC M g.val) - S * U g

lemma error_cocycle (ht : IsSystem w T) (hu : IsSystem w U) (g k : G) :
    error T U S (g*k) = T g * (error T U S k).map (onC M g.val) +
      error T U S g * (U k).map (onC M g.val) := by
  have e : S.map (onC M (g*k).val) = (S.map (onC M k.val)).map (onC M g.val) :=
    Matrix.ext fun _ _ => mul_smul g.val k.val _
  unfold error
  rw [ht.cocycle, hu.cocycle, e, mm_sub, Matrix.map_mul, Matrix.map_mul, mul_sub, sub_mul]
  simp only [mul_assoc, sub_add_sub_cancel]

variable [NeZero h] {d : ℤ}

lemma leading (b : IsBase w W) (ht : Over w W T) (hu : Over w W U)
    (hs : Balanced w w S) (he : ∀ g, ShiftGE w w d (error T U S g)) :
    Error.Leading w W d (fun g => shiftPart w w d (error T U S g)) where
  cont := continuous_shiftPart.comp ((ht.cont.mul
    ((continuous_onC M S).comp continuous_subtype_val)).sub (continuous_const.mul hu.cont))
  shift _ := shiftHomog_shiftPart
  bal g := (((ht.balanced g).mul (hs.act _)).sub (hs.mul (hu.balanced g))).part d
  cocycle g k := by
    rw [error_cocycle ht.toIsSystem hu.toIsSystem, shiftPart_add,
      (ht.triangular g).part_zero_mul ((he k).map (onC M g.val)),
      (he g).part_mul_zero ((hu.triangular k).map (onC M g.val)),
      ht.gr, shiftPart_map, shiftPart_map, hu.gr, b.fixedWC g]
  coboundary i := by
    have e (g : G) : (error T U S g).map (ev M i) =
        (T g).map (ev M i) * (S.map (ev M i)).map (onD g.val)
          - S.map (ev M i) * (U g).map (ev M i) := by
      rw [error, mm_sub, Matrix.map_mul, Matrix.map_mul, m_ev_on]
    obtain ⟨Y,hY⟩ := discrepancy (ht.tri i) (hu.tri i)
      (fun g => (ht.triangular g).map _) (fun g => (hu.triangular g).map _)
      (S.map (ev M i)) d (fun g => e g ▸ (he g).map (ev M i))
    exact ⟨Y, fun g => by rw [← shiftPart_map, e, hY, shiftPart_map,
      shiftPart_map, ht.gr, hu.gr]⟩

/-- Admissible target through orders below d. -/
def Target (w : n → ℤ) (W : G →* Matrix n n (M.E h)) (d : ℤ)
    (U : G → Matrix n n (M.C h)) : Prop :=
  Over w W U ∧ Strong U ∧ (d ≤ h → U = WC W)

lemma next_target (D : LogData p) (b : IsBase w W) (hu : Target w W d U)
    {N : Matrix n n (M.E h)} (m : Mono w W N) (hN : d ≠ h → N = 0) :
    ∃ U', Target w W (d+1) U' ∧ ∀ g : G,
      ShiftGE w w d (U' g - U g) ∧
      shiftPart w w d (U' g - U g) = logTerm D N g.val * WC W g := by
  by_cases ed : d = h
  · subst d
    rw [hu.2.2 le_rfl]
    exact ⟨_, ⟨m.over_normal D b, m.strong D b, by omega⟩, m.leading D b⟩
  · refine ⟨U, ⟨hu.1,hu.2.1,fun h => hu.2.2 (by omega)⟩, fun g => ?_⟩
    rw [sub_self]
    refine ⟨.zero, ?_⟩
    rw [shiftPart_zero, hN ed, logTerm, Matrix.map_zero _ (map_zero _), smul_zero, zero_mul]

/-- Stage d in intertwining with a strongly solvable system. -/
def Step (w : n → ℤ) (W : G →* Matrix n n (M.E h))
    (T : G → Matrix n n (M.C h)) (d : ℤ) : Prop :=
  ∃ U S, Target w W d U ∧ Balanced w w S ∧ shiftPart w w 0 S = 1 ∧
    ∀ g, ShiftGE w w d (error T U S g)

lemma start (b : IsBase w W) (ht : Over w W T) : Step w W T 1 := by
  refine ⟨_, 1, ⟨b.over,b.strong,fun _ => rfl⟩, .one, shiftPart_zero_one, fun g => ?_⟩
  rw [error, mm_one, mul_one, one_mul, ← ht.gr]
  exact (ht.triangular g).sub_part

lemma next_step (h1 : H1.Theorem) (D : LogData p) (b : IsBase w W) (ht : Over w W T)
    (hd : 0 < d) (stage : Step w W T d) : Step w W T (d+1) := by
  obtain ⟨U,S,hu,hs,h0,he⟩ := stage
  obtain ⟨x,N,sx,bx,m,hN,eqn⟩ := (leading b ht hu.1 hs he).correct h1 D b hd
  obtain ⟨V,hv,e⟩ := next_target D b hu m hN
  refine ⟨V,S-x,hv,hs.sub bx, by rw [shiftPart_sub,h0,sx.ge.part_zero hd,sub_zero], fun g => ?_⟩
  have change_eq : error T V (S-x) g =
      error T U S g - (T g * x.map (onC M g.val) - x * V g + S * (V g - U g)) := by
    unfold error
    rw [mm_sub, mul_sub, sub_mul, mul_sub]
    abel
  have t := ht.triangular g
  have v := hv.1.triangular g
  have a := sx.ge.map (onC M g.val)
  rw [change_eq]
  apply ShiftGE.of_part_zero
  · exact (he g).sub (((t.zero_mul a).sub (sx.ge.mul_zero v)).add
      (hs.triangular.zero_mul (e g).1))
  · rw [shiftPart_sub, shiftPart_add, shiftPart_sub, t.part_zero_mul a,
      sx.ge.part_mul_zero v, hs.triangular.part_zero_mul (e g).1, h0, one_mul,
      ht.gr, hv.1.gr, (e g).2, shiftPart_map, sx.part_eq, eqn, sub_self]

theorem stable (h1 : H1.Theorem) (D : LogData p) (b : IsBase w W)
    (ht : Over w W T) (i : ZMod h) : Stable (fun g => (T g).map (evB M i)) := by
  have all_steps (k : ℕ) : Step w W T (k+1) := by
    induction k with
    | zero => rw [Nat.cast_zero, zero_add]; exact start b ht
    | succ k ih =>
      rw [Nat.cast_succ]
      exact next_step h1 D b ht (by omega) ih
  obtain ⟨d,hd⟩ := (Set.finite_range (fun ij : n × n => w ij.1 - w ij.2)).bddAbove
  obtain ⟨U,S,hu,hs,h0,he⟩ := all_steps d.toNat
  have exact_intertwiner (g : G) : T g * S.map (onC M g.val) = S * U g := by
    rw [← sub_eq_zero]
    ext j k : 1
    exact he g (lt_of_le_of_lt (hd (Set.mem_range_self (j,k))) (by omega))
  have good : Good (BS p) (S.map (evB M i)) :=
    Good.unipotent (hs.semistable i) (hs.triangular.map _) (by rw [shiftPart_map, h0, mm_one])
  refine (hu.2.1.stable i).transfer good (fun g => ?_)
  rw [← m_evB_on, ← Matrix.map_mul, exact_intertwiner, Matrix.map_mul]

end Normalize

theorem SystemsPotential.assemblyStep (h1 : H1.Theorem) (gen : Deep.BSGen)
    (sen : Arith.Local.Sen.Theorem) : SystemsPotential := by
  intro p _ M h _ n _ _ w G T ht
  obtain ⟨D⟩ := LogData.exists_data p gen
  obtain ⟨K,k,W,b,e⟩ := ht.prepared sen
  exact ⟨K,k,Normalize.stable h1 D b e 0⟩

end OAI.NumberTheory.Transcendence.FF.Pmt
