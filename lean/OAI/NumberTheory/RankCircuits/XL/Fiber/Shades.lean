module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Frob
public import OAI.NumberTheory.RankCircuits.XL.Auto.Fricke

/-!
# Two conjugate functions from a needle

Write Q for the q-power part of the level. We have the following
degeneracy pullbacks of f:
* yin: Qth power gives f at a sail with standard line (i.e. after reduction);
* yang: a Qth power at such a sail;
* they agree at a sail transverse to both standard axes.

We only need the local consequence for our length arguments; uniformizing
parameters on any one component won't need to be explicitly constructed.

The construction uses our particular Frobenius motion (`dawn`).
Thus yin is given by applying its inverse n times; yang is given
by the Fricke motion (with the same base motion) and the two are
conjugate under a turn.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Auto.GL2

namespace Page

variable (A : Page q)

/-- Fricke motion. -/
def swing : CX :=
  helm (Reel.turn (q := q))⁻¹ * (dawn q ^ A.n)⁻¹

lemma swing_ga : A.swing.ga = Wq q A.n := by
  have p : (dawn q ^ A.n).ga = (dawn q).ga ^ A.n := map_pow (Duo.gaHom cyclC) _ _
  rw [swing,Duo.mul_ga,helm_ga,← hereG_kin,Subgroup.coe_inv,map_inv (kin q),
    Duo.inv_ga,p,dawn_ga,← map_pow (hereG q),← map_inv (hereG q),
    ← map_mul]
  unfold Reel.turn Wq Hecke.w
  simp

lemma swing_sq : (A.swing*A.swing).ga ∈ Subgroup.center GA := by
  rw [Duo.mul_ga,A.swing_ga]
  exact Wq_sq_center ..

lemma swing_mem : A.swing ∈ harbor q :=
  mul_mem (helm_harbor _) (inv_mem (pow_mem (dawn_mem _) _))

lemma swing_level {g} (h : g ∈ (Level.full (plinth q)).ga)
    (k : evG q g ∈ (flag q A.n).map (kin q)) :
    A.swing.ga⁻¹ * g * A.swing.ga ∈ (Level.full (plinth q)).ga := by
  rw [A.swing_ga,Level.mem_ga_iff]
  intro l
  rw [map_mul,map_mul,map_inv,Wq]
  by_cases e : l = q
  · subst l
    obtain ⟨_,m,t⟩ := k
    obtain ⟨_,_,u⟩ := Hecke.conjugate_w_exists _ _ _ m
    rw [Level.full_of_not_dvd (tame_plinth q), evG_hereG,
      ← t, mul_assoc, u, inv_mul_cancel_left]
    exact ⟨_,trivial,rfl⟩
  simpa [e] using (Level.mem_ga_iff ..).mp h l

def base (q) := first q 0

lemma baseK : (base q).K = snow q := frost_zero _

lemma baseM : (base q).M = plinth q := by simp [base,first,M]

lemma base_level : Level.full (base q).M = Level.full (plinth q) := by rw [baseM]

lemma base_le : base q ≤ A := A.first_le (Nat.zero_le _)

lemma base_keep {a : CX} (h : a ∈ harbor q) (c) (m : c ∈ (base q).K) :
    a.base c ∈ (base q).K := by
  rw [baseK] at *
  obtain ⟨_,e⟩ := mem_harbor.mp h
  rw [← e]
  exact rise_mem_snow _ _ m

variable [FiberAPI]

lemma swing_page : Sends A.swing (base q).F A.F := by
  refine sends_page ?_ (fun c h =>
    Terrace.mono A.base_le.2 (base_keep A.swing_mem c h))
  intro g h
  rw [base_level]
  exact A.swing_level
    (Level.ga_mono (Level.full_anti (NeZero.ne _) A.plinth_dvd) h)
    (Subgroup.map_mono (A.slot.symm ▸ ball_le_flag q A.n)
      ((Level.mem_ga_iff ..).mp h q))

lemma doubled : Sends (A.swing*A.swing) (base q).F (base q).F := by
  refine sends_page (fun g h => ?_) (base_keep (mul_mem A.swing_mem A.swing_mem))
  rwa [mul_assoc,Subgroup.mem_center_iff.mp A.swing_sq g,inv_mul_cancel_left]

lemma quiet_base {x} (h : x ∈ (base q).F) : Quiet (deck (plinth q)) x :=
  Deck.quiet.mpr (by rw [← baseM]; exact (base q).level h)

/-- Qth root direction. -/
def yin (f : X) : X := (dawn q ^ A.n)⁻¹ • f

/-- Turn. -/
def yang (f : X) : X := A.swing • f

/-- Base parameter transformed. -/
def shade (f : X) : X := (A.swing*A.swing) • f

omit [FiberAPI] in
lemma yin_turn (f) : A.yin f = helm (Reel.turn (q := q)) • A.yang f := by
  rw [yang,swing,mul_smul,map_inv,smul_inv_smul]; rfl

end Page

namespace Needle

variable [FiberAPI] {t f : X} (p : Needle q t f)
include p

variable (A : Page q)

lemma yin_shine : Shine q (A.yin f) :=
  p.shine.smul (inv_mem (pow_mem (dawn_mem _) _))

lemma yang_mem {x : A.Point} (c : x.Clear) : A.yang f ∈ x.R :=
  c.chart A.swing_mem A.swing_page p.param (p.affine _)

lemma yin_mem {x : A.Point} (c : x.Clear) : A.yin f ∈ x.R := by
  rw [A.yin_turn,Page.yang,← mul_smul]
  exact c.chart (mul_mem (helm_harbor _) A.swing_mem)
    ((show Sends _ A.F A.F from A.staysF _ (helm_mem _)).mul A.swing_page)
    p.param (p.affine _)

lemma shade_mem {x : A.Point} (c : x.Clear) : A.shade f ∈ x.R :=
  c.chart (mul_mem A.swing_mem A.swing_mem)
    (fun _ h => Page.mono A.base_le (A.doubled h))
    p.param (p.affine _)

lemma shade_quiet : Quiet (deck (plinth q)) (A.shade f) :=
  Page.quiet_base (A.doubled (p.field _))

lemma yang_dawn :
    A.yang f = dawn q ^ A.n • A.shade f := by
  rw [← inv_smul_eq_iff]
  change A.yin (A.yang f) = _
  rw [A.yin_turn,Page.yang,Page.yang,← mul_smul A.swing]
  exact p.shade_quiet A (helm_mem _)

lemma yang_flag {g : Reel q} (h : g.1 ∈ flag q A.n) :
    helm g • A.yang f = A.yang f := by
  rw [Page.yang, ← inv_smul_eq_iff, ← mul_smul, ← mul_smul]
  refine p.quiet (mem_deck.mpr
    ⟨A.swing_level (mem_deck.mp (helm_mem g)).1 ?_, by simp [helm_base]⟩)
  rw [helm_ga,← hereG_kin,evG_hereG]
  exact ⟨_,h,rfl⟩

lemma yang_power {g : Reel q} (e : line A.n g.1 = line A.n 1) :
    (whirl g).w (A.yang f - (A.shade f) ^ (q.val ^ A.n)) < 1 := by
  have h := (mem_flag ..).mpr (line_eq_one.mp e)
  have s := p.shine.smul (mul_mem A.swing_mem A.swing_mem)
  rw [whirl_w,smul_sub,p.yang_flag A (inv_mem h),smul_pow',
    p.shade_quiet A (helm_mem _),p.yang_dawn]
  exact Dawn.iter (s (mast q)).le _

lemma yin_mast :
    glow q (f - (A.yin f) ^ (q.val ^ A.n)) < 1 := by
  have h := (p.yin_shine A (mast q)).le
  have k := Dawn.iter h A.n
  rwa [Page.yin,smul_inv_smul] at k

-- Any spin with c a unit: upper times turn times an upper triangular.
lemma turned (g : Reel q) (h : IsUnit g.1.c) :
    ∃ z : ℤ_[q], helm g • A.yang f = helm (Reel.upper z) • A.yin f := by
  obtain ⟨z,e⟩ := exists_upper_turn _ h
  refine ⟨z,?_⟩
  rw [A.yin_turn,← mul_smul,← map_mul,← inv_smul_eq_iff,
    ← mul_smul,← map_inv,← map_mul]
  exact p.yang_flag A ((mem_flag ..).mpr (by
    change residue q A.n ((upper z * turn)⁻¹ * g.1).c = 0
    rw [e,map_zero]))

lemma yang_under (g : Reel q) (h : IsUnit g.1.c) :
    glow q (f - (helm g • A.yang f) ^ (q.val ^ A.n)) < 1 := by
  obtain ⟨z,e⟩ := p.turned A g h
  rw [e,← smul_pow']
  -- push the mast relation through the unipotent
  have k := p.yin_mast A
  rwa [← upper_same z,smul_sub,p.quiet (helm_mem _)] at k

lemma yin_power {g : Reel q} (h : IsUnit g.1.a) :
    (whirl g).w (f - (A.yin f) ^ (q.val ^ A.n)) < 1 := by
  rw [whirl_w,smul_sub,p.quiet (helm_mem _),smul_pow', A.yin_turn,
    ← mul_smul,← map_mul]
  refine p.yang_under A _ ?_
  change IsUnit (g.1⁻¹ * turn).c
  simpa [inv_d, Reel.det]

lemma across {g : Reel q} (a : IsUnit g.1.a) (c : IsUnit g.1.c) :
    (whirl g).w (A.yin f - A.yang f) < 1 := by
  rw [whirl_w,smul_sub,A.yin_turn,← mul_smul,← map_mul]
  obtain ⟨z,e⟩ := p.turned A g⁻¹ (by simpa [inv_c,Reel.det])
  obtain ⟨y,d⟩ := p.turned A (g⁻¹*Reel.turn) (by
    change IsUnit (g.1⁻¹ * turn).c
    simpa [inv_d,Reel.det])
  have h := (p.yin_shine A (mast q)).le
  rw [d,e,← sub_sub_sub_cancel_right _ _ (A.yin f)]
  mist only [upper_small z h,upper_small y h]

end Needle
end OAI.NumberTheory.RankCircuits.XL.Fiber
