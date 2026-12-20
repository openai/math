module

public import OAI.NumberTheory.ShaAV.MX.Path.Forward
public import OAI.NumberTheory.ShaAV.MX.Path.Translate
public import OAI.NumberTheory.ShaAV.MX.Path.Rank

/-!
# Pair comparison through a common section space
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Jets.Raw Filter MvPowerSeries

namespace SAV.MX.Path

variable [NNData] {X : AV} {A : DynData X} {l : ℕ}

local notation "Grid" => A.u.Grid (2^l)
local notation "σ" => Fin X.g

variable [ArchTorusKit] [X.Algebraic]

private lemma spot_base (z : X) (a : A.Path) (g : Grid) :
    (spot A l z a g).base = A.point l g + z := by
  simp [spot, a.2.1]

private lemma frame_ne [X.Standard] (hl : 2^l ∣ A.u.D) {z : X} (hz : z ∈ A.Z)
    (a : A.Path) (g : Grid) :
    frame X A.b l (spot A l z a g).base ≠ 0 := by
  rw [spot_base, frame, smul_add, A.point_killed, zero_add]
  exact mul_ne_zero (X.normer_ne_zero _ _) (A.avoid_ne hl hz)

variable [NNTheory] [PathKit]

private lemma adm_spot (hl : 2^l ∣ A.u.D) (a : A.Path) (g : Grid) :
    (spot A l 0 a g).Adm A.K := by
  rw [spot, add_zero]
  have h := A.rat _ (A.point_mem hl g)
  exact (((PV.Inf.adm_lift h).add a.2.2 A.defined).rename _).add
    ((X.param.adm_inc A.defined (X.param_defined A.defined) l).rename _) A.defined


variable (W : Draw A l)

private lemma shifted (j k : ℕ) (z : X) (a : A.Path) (s : ProbeSide A.K Grid σ) (i h) :
    (s.side.mat X.wt (A.N l j) k (A.t l j) * (W.pack j).forward z a k) i h =
      coeff (key i) (s.fac i.1.1 ^ A.t l j *
        (frameEval X A.b l (W.m + W.n j)
          ((spot A l z a i.1.1).subst (s.change.extVar σ)) (W.col j h.1) *
        rename Sum.inl (s.change.var () ^ h.2.rev.val))) := by
  rw [s.action _ _ _ _ _ i h (signal W j z a h i.1.1) (fun i' he => by rw [forward, he])]
  have hs := s.change.hs_extVar σ
  rw [signal, subst_mul hs, subst_pow hs, subst_X hs, Change.extVar_inl,
    frameEval_subst _ _ _ _ _ _ hs, map_pow]

variable [X.Standard]

private def target (A : DynData X) (l j : ℕ) := (A.T l - 1 + 1) * A.t l j

private lemma original (a : Bool → A.Path) :
    ∀ᶠ j in atTop, ∀ k, Comes A.b l (target A l j)
      (fun p => spot A l 0 (a p.1) p.2) (fun d => (W.pack j).forward 0 (a d) k) := by
  let x := fun p : Bool × Grid => spot A l 0 (a p.1) p.2
  filter_upwards [W.good] with j hj k h
  have he : W.m + W.n j ≤ target A l j := by
    rw [hj.degree]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)

  refine ⟨_, space_mono A.b l x (fun _ => frame_ne W.dvd A.zero_mem _ _) he
    (out_mem A.b l x (W.col_mem j h.1) (MvPowerSeries.X () ^ h.2.rev.val)),
    fun d i => ?_⟩
  dsimp only
  rw [forward, signal, out, map_pow, rename_X]

variable [ShiftLaw] {z : X} (hz : z ∈ A.Z) (a b : Bool → A.Path)
variable (c : Change A.K) {y : X.Arc Unit} (hy : y.Adm A.K)
variable (h : ∀ d, X.lift z + (b d).1.subst c.var = (a d).1 + y)

include hz hy h

private lemma transformed :
    ∃ s : Bool → ProbeSide A.K Grid σ,
      ∀ᶠ j in atTop, ∀ k, Comes A.b l (target A l j)
        (fun p => spot A l 0 (a p.1) p.2)
        (fun d => (s d).side.mat X.wt (A.N l j) k (A.t l j) *
          (W.pack j).forward z (b d) k) := by
  let x := fun p : Bool × Grid => spot A l 0 (a p.1) p.2
  have he (p : Bool × Grid) :
      (spot A l z (b p.1) p.2).subst (c.extVar σ) = moved x y p := by
    dsimp only [spot, moved, x, Change.extVar]
    rw [← pathPoint_subst _ _ _ c.cc, PV.Inf.add_subst, PV.Inf.subst_lift,
      PV.Inf.lift_add, add_assoc, h, ← add_assoc, add_zero]
    rw [pathPoint, pathPoint, PV.Inf.add_rename, add_right_comm]
  have hx' (p) : frame X A.b l (moved x y p).base ≠ 0 := by
    rw [← he]
    exact frame_ne W.dvd hz _ _
  obtain ⟨u,hA,hU,hm⟩ := translate A.b l (A.T l - 1) x y
    (fun _ => frame_ne W.dvd A.zero_mem _ _) hx' A.defined A.pole.mem
    (fun _ => adm_spot W.dvd _ _) hy
  let s (d) : ProbeSide A.K Grid σ :=
    ⟨c, fun g => u (d,g), fun _ => hA _, fun _ => hU _⟩
  refine ⟨s, ?_⟩
  filter_upwards [W.good] with j hj k q
  have hd : W.m + W.n j = (A.T l - 1) * A.t l j := hj.degree
  have hf := W.col_mem j q.1
  rw [hd] at hf
  refine ⟨_, hm _ _ hf (c.var () ^ q.2.rev.val), fun d i => ?_⟩
  dsimp only
  rw [shifted, hd, Pi.mul_apply, out, ← he]
  rfl


lemma compare (hl : 2^l = A.u.D) (e : Fin A.u.dim)
    (ha₀ : a false = A.still) (ha₁ : a true = A.axis e) :
    ∃ p, ∀ᶠ j in atTop, Step (W.pack j) z (b false) (b true) e j p := by
  obtain ⟨s,hs⟩ := transformed W hz a b c hy h
  obtain ⟨p,hp⟩ := margin (s true).symm
  obtain ⟨q,hq⟩ := margin (s false)
  refine ⟨max p q, ?_⟩
  filter_upwards [hs, original W a, identity W, A.dimension_bound l]
    with j hu hv hid hd k
  refine ⟨_, _, hp _ (le_max_left ..) j k, hq _ (le_max_right ..) j k, ?_⟩

  let I := Row Grid X.wt (A.N l j) k
  let F (z : X) (a : A.Path) : Matrix I I ℂ := (W.pack j).forward z a k
  let M (s : ProbeSide A.K Grid σ) : Matrix I I ℂ :=
    s.side.mat X.wt (A.N l j) k (A.t l j)
  let ε := 1 / A.u.P ^ (20 * Param.A)
  let D := Module.finrank ℂ (X.forms (4^l * target A l j))
  let E := M (s true) * F z (b true) -
    F 0 (a true) * (M (s false) * F z (b false))
  have hr : Fintype.card I + E.rank ≤ k * D := by
    have hh := rank_bound (hv k) (hu k) (by rw [ha₀]; exact hid k)
    exact hh

  have hinv : M (s true).symm * M (s true) = 1 :=
    mul_eq_one_comm.mp ((s true).mul_symm ..)
  change ((F z (b true) -
    M (s true).symm * F 0 (A.axis e) * M (s false) * F z (b false)).rank : ℝ) ≤
    ε * Fintype.card I
  have hm : M (s true).symm * E = F z (b true) -
      M (s true).symm * F 0 (A.axis e) * M (s false) * F z (b false) := by
    unfold E
    simp only [mul_sub, ← mul_assoc, hinv, one_mul, ha₁]
  rw [← hm]
  refine le_trans (Nat.cast_le.mpr (Matrix.rank_mul_le_right _ _)) ?_
  rw [← add_le_add_iff_left (Fintype.card I : ℝ), ← Nat.cast_add, ← one_add_mul]
  refine (Nat.cast_le.mpr hr).trans ?_
  have hc : Fintype.card I = Fintype.card (A.Slot l j) * k := by
    change Fintype.card (A.Slot l j × Fin k) = _
    rw [Fintype.card_prod, Fintype.card_fin]
  rw [hc, Nat.cast_mul, Nat.cast_mul, mul_comm (k : ℝ), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hε : A.defect l ≤ ε := by
    rw [A.defect_full hl]; unfold ε; money only
  refine (hd _ ?_).trans (mul_le_mul_of_nonneg_right (by gcongr) (Nat.cast_nonneg _))
  rw [target, add_mul, one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _)

end SAV.MX.Path
