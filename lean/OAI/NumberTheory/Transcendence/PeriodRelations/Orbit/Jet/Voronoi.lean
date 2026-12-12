module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Jet.Continuation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Voronoi cells and disk chains

To route paths through disk chains, we use a finite closed cover by
cells. A clipping map puts points into a safe region, consistently
across cells (for too-close points or points outside).

Cells inside a large ball are based on nearest puncture and direction
from it. In such a cell we can hop (between clips) by radial moves
plus a short jump. Costs independent of how cells intersect.

Main lemma: `chains_of_walk`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Jet.Lens
namespace Voronoi

open Curves Kernel Set Metric
open scoped RealInnerProductSpace

variable {A : Finset ℂ} {a b x y d : ℂ}

def vor (A : Finset ℂ) (a : ℂ) : Set ℂ := {x | ∀ b ∈ A, dist x a ≤ dist x b}

lemma closed_vor : IsClosed (vor A a) := by
  simp only [vor,ofPred_forall]
  exact isClosed_biInter fun b _ => isClosed_le (by fun_prop) (by fun_prop)

lemma convex_vor : Convex ℝ (vor A a) := by
  simp only [vor,ofPred_forall]
  refine convex_iInter fun b => convex_iInter fun _ => ?_
  rw [show {x | dist x a ≤ dist x b} =
      {x | (‖a‖^2 - ‖b‖^2)/2 ≤ ⟪a-b,x⟫} by
    ext x
    simp only [mem_ofPred_eq]
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_comm x a,dist_comm x b,
      dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,inner_sub_left]
    constructor <;> intro h <;> linarith]
  exact convex_halfSpace_ge (innerₗ ℂ (a-b)).isLinear _

lemma exists_vor (ne : A.Nonempty) (x : ℂ) : ∃ a ∈ A, x ∈ vor A a :=
  Finset.exists_min_image A (dist x) ne

/-! ## Cones -/

abbrev dir := NormedSpace.normalize (V := ℂ)

def cone (d : ℂ) : Set ℂ := {x | dist x (‖x‖ • d) ≤ ‖x‖ / 100}

lemma closed_cone : IsClosed (cone d) := isClosed_le (by fun_prop) (by fun_prop)

lemma cone_iff (hx : 0 < ‖x‖) :
    x ∈ cone d ↔ dist (dir x) d ≤ 1/100 := by
  rw [← mul_le_mul_iff_right₀ hx,← mul_div_assoc,mul_one,← Real.norm_of_nonneg hx.le,
    ← dist_smul₀]
  simp [cone,dir]

lemma net : ∃ D : Finset ℂ, (∀ d ∈ D, ‖d‖ = 1) ∧
    ∀ x, 0 < ‖x‖ → ∃ d ∈ D, x ∈ cone d := by
  obtain ⟨S,hS,f,cov⟩ := (isCompact_sphere (0:ℂ) 1).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/100)
  refine ⟨f.toFinset,fun d hd => mem_sphere_zero_iff_norm.mp
    (hS (f.mem_toFinset.mp hd)),fun x hx => ?_⟩
  obtain ⟨d,hd,h⟩ := mem_iUnion₂.mp (cov (show dir x ∈ sphere 0 1 from
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr
      (norm_pos_iff.mp hx))))
  exact ⟨d,f.mem_toFinset.mpr hd,(cone_iff hx).mpr (mem_ball.mp h).le⟩

structure Points (d u : ℂ) : Prop where
  unit : ‖u‖ = 1
  close : dist u d ≤ 1/100
  dot : 9/10 ≤ ⟪d,u⟫

lemma points (hd : ‖d‖ = 1) (hx : x ∈ cone d) (pos : 0 < ‖x‖) :
    Points d (dir x) := by
  have un := NormedSpace.norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp pos)
  have cl := (cone_iff pos).mp hx
  refine ⟨un,cl,?_⟩
  rw [dist_comm,dist_eq_norm] at cl
  have sq := pow_le_pow_left₀ (norm_nonneg _) cl 2
  rw [norm_sub_sq_real,hd,un] at sq
  linarith

lemma Points.dist_bound {u v : ℂ} (pu : Points d u) (pv : Points d v)
    {r : ℝ} (hr : 0 ≤ r) : dist (r • u) (r • v) ≤ r/50 := by
  rw [dist_smul₀,Real.norm_of_nonneg hr,div_eq_mul_one_div]
  gcongr
  linarith [dist_triangle_right u v d,pu.close,pv.close]

variable {R K : ℝ}

/-! ## Clipping -/

lemma tiny_nearest (G : Setup A R K) (ha : a ∈ A) (hx : dist x a ≤ 1/R)
    (hb : b ∈ A) (hne : b ≠ a) : dist x a < dist x b := by
  have gap := G.geo.sep ha hb hne.symm
  rw [div_eq_mul_one_div] at gap
  linarith [dist_triangle a x b,dist_comm a x,one_div_pos.mpr G.geo.pos]

lemma tiny_vor (G : Setup A R K) (ha : a ∈ A) (hx : dist x a ≤ 1/R) :
    x ∈ vor A a := by
  intro b hb
  rcases eq_or_ne b a with rfl | h
  · exact le_rfl
  exact (tiny_nearest G ha hx hb h).le

lemma farthest (G : Setup A R K) (ha : a ∈ A) (hx : R ≤ ‖x‖) :
    1/R < dist x a := by
  rw [dist_eq_norm]
  have : 1/R ≤ 1 := (div_le_one G.geo.pos).mpr G.geo.one_le
  linarith [G.geo.norm_le ha,G.geo.large,norm_le_norm_sub_add x a]

lemma sepU {t : U A} (ha : a ∈ A) : 0 < dist (t:ℂ) a :=
  dist_pos.mpr fun e => t.prop (e.symm ▸ ha)

lemma tiny_point {u : ℂ} (un : ‖u‖ = 1) (r : ℝ) (hr : 0 ≤ r) :
    dist (a + r • u) a = r := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,un,mul_one,Real.norm_of_nonneg hr]

structure Clip (R : ℝ) (x y : U A) : Prop where
  fixed : InCore R x → y = x
  near {a : ℂ} : a ∈ A → dist (x:ℂ) a < 1/R → (y:ℂ) = a + (1/R) • dir ((x:ℂ)-a)
  far : R ≤ ‖(x:ℂ)‖ → (y:ℂ) = R • dir x

lemma exists_clip (G : Setup A R K) (x : U A) : ∃ y, Clip R x y := by
  have rp := G.geo.pos
  have ip := one_div_pos.mpr rp
  rcases lt_or_ge R ‖(x:ℂ)‖ with hx | hx
  · let z := R • dir x
    have nz : ‖z‖ = R := by
      rw [norm_smul,NormedSpace.norm_normalize_eq_one_iff.mpr
        (norm_pos_iff.mp (rp.trans hx)),mul_one,Real.norm_of_nonneg rp.le]
    have hz : z ∈ U A := fun h => by linarith [G.geo.norm_le h]
    exact ⟨⟨z,hz⟩, fun h => absurd h.norm_le hx.not_ge,
      fun ha hd => absurd hd (farthest G ha hx.le).not_gt,fun _ => rfl⟩
  by_cases h : ∃ a ∈ A, dist (x:ℂ) a < 1/R
  · obtain ⟨a,ha,d⟩ := h
    let z := a + (1/R) • dir ((x:ℂ)-a)
    have dz : dist z a = 1/R := tiny_point
      (NormedSpace.norm_normalize_eq_one_iff.mpr
        (sub_ne_zero.mpr (dist_pos.mp (sepU ha)))) _ ip.le
    have hz : z ∈ U A := fun bad => by
      have := tiny_vor G ha dz.le z bad
      rw [dz,dist_self] at this
      exact ip.not_ge this
    refine ⟨⟨z,hz⟩,fun h => absurd d (h.le_dist ha).not_gt,?_,
      fun ge => absurd d (farthest G ha ge).not_gt⟩
    intro b hb hd
    rcases eq_or_ne b a with rfl | ne
    · rfl
    exact absurd (tiny_vor G hb hd.le a ha) (tiny_nearest G ha d.le hb ne).not_ge
  refine ⟨x,fun _ => rfl,fun ha hd => (h ⟨_,ha,hd⟩).elim,fun le => ?_⟩
  rw [le.antisymm hx,NormedSpace.norm_smul_normalize]

/-! ## Cells -/

def cell (R : ℝ) (d : ℂ) : Option A → Set ℂ
| none => {x | R ≤ ‖x‖} ∩ cone d
| some a => ({x | ‖x‖ ≤ R} ∩ vor A a) ∩ ((· - (a:ℂ)) ⁻¹' cone d)

lemma closed_cell (i : Option A) : IsClosed (cell R d i) := by
  cases i with
  | none => exact (isClosed_le continuous_const continuous_norm).inter closed_cone
  | some a =>
    exact ((isClosed_le continuous_norm continuous_const).inter closed_vor).inter
      (closed_cone.preimage (continuous_id.sub continuous_const))

lemma cover_cell (G : Setup A R K) (ne : A.Nonempty) {D : Finset ℂ}
    (cov : ∀ x, 0 < ‖x‖ → ∃ d ∈ D, x ∈ cone d)
    (t : U A) : ∃ j : D × Option A, (t:ℂ) ∈ cell R j.1 j.2 := by
  rcases le_total R ‖(t:ℂ)‖ with hi | lo
  · obtain ⟨d,hd,mem⟩ := cov t (G.geo.pos.trans_le hi)
    exact ⟨(⟨d,hd⟩,none),hi,mem⟩
  · obtain ⟨a,ha,v⟩ := exists_vor ne t
    obtain ⟨d,hd,mem⟩ := cov ((t:ℂ)-a) (by rw [← dist_eq_norm]; exact sepU ha)
    exact ⟨(⟨d,hd⟩,some ⟨a,ha⟩),⟨lo,v⟩,mem⟩

lemma patch_far (G : Setup A R K) (hd : ‖d‖ = 1) {clip : U A → U A}
    (ok : ∀ t, Clip R t (clip t)) (n : ℕ) (hn : 1 ≤ n) :
    Patch (fat A R) K n clip (cell (A := A) R d none) := by
  have rp := G.geo.pos
  let V := {z | R/2 ≤ ⟪d,z⟫}
  have mem (u : ℂ) (p : Points d u) (r : ℝ) (hr : R ≤ r) : r • u ∈ V := by
    change _ ≤ ⟪_,_⟫
    rw [real_inner_smul_right]
    exact le_trans (by linarith)
      (mul_le_mul_of_nonneg_left p.dot (rp.le.trans hr))
  have before (t : U A) (p : Points d (dir t)) (hr : R ≤ ‖(t:ℂ)‖) : (t:ℂ) ∈ V := by
    rw [← NormedSpace.norm_smul_normalize (t:ℂ)]
    exact mem _ p _ hr
  have sub : V ⊆ U A := by
    intro z hz bad
    have := (le_abs_self _).trans (abs_real_inner_le_norm d z)
    rw [hd] at this
    change R/2 ≤ _ at hz
    linarith [G.geo.norm_le bad]
  rintro x y ⟨hx,cx⟩ ⟨hy,cy⟩
  change R ≤ ‖(x:ℂ)‖ at hx
  change R ≤ ‖(y:ℂ)‖ at hy
  have px := points hd cx (rp.trans_le hx)
  have py := points hd cy (rp.trans_le hy)
  refine ⟨V,convex_halfSpace_ge (innerₗ ℂ d).isLinear _,sub,
    before _ px hx,by rw [(ok x).far hx]; exact mem _ px _ le_rfl,
    before _ py hy,by rw [(ok y).far hy]; exact mem _ py _ le_rfl,
    Chain.mono (Chain.one ?_) hn⟩
  have nx : ‖(clip x:ℂ)‖ = R := by
    rw [(ok x).far hx,norm_smul,px.unit,mul_one,Real.norm_of_nonneg rp.le]
  refine G.hop_small (R/2) ?_ (by linarith) (by linarith) ?_ ?_
  · linarith [(div_le_one rp).mpr G.geo.one_le,G.geo.one_le]
  · intro a ha
    rw [dist_eq_norm]
    linarith [norm_le_norm_sub_add (clip x:ℂ) a,G.geo.norm_le ha]
  · rw [(ok x).far hx,(ok y).far hy]
    exact (px.dist_bound py rp.le).trans (by linarith)

def wedge (A : Finset ℂ) (d a : ℂ) := vor A a ∩ {z | ⟪d,a⟫ < ⟪d,z⟫}

lemma convex_wedge : Convex ℝ (wedge A d a) :=
  convex_vor.inter (convex_halfSpace_gt (innerₗ ℂ d).isLinear _)

lemma sub_wedge : wedge A d a ⊆ U A := by
  intro z hz bad
  have le := hz.1 z bad
  rw [dist_self,dist_le_zero] at le
  subst z
  exact (lt_irrefl ⟪d,a⟫) hz.2

lemma spoke (G : Setup A R K) (hd : ‖d‖ = 1) (ha : a ∈ A)
    {t v : U A} (ok : Clip R t v) (h : (t:ℂ) ∈ cell R d (some (⟨a,ha⟩:A))) :
    (t:ℂ) ∈ wedge A d a ∧ (v:ℂ) ∈ wedge A d a ∧
    ∃ (u : ℂ) (b : U A), Points d u ∧ (b:ℂ) = a + (1/R) • u ∧
      (b:ℂ) ∈ wedge A d a ∧
      Chain (fat A R) K (2^A.card * 3) (direct b v) := by
  let r := dist (t:ℂ) a
  let u := dir ((t:ℂ)-a)
  have rp : 0 < r := sepU ha
  have ht : ‖(t:ℂ)‖ ≤ R := h.1.1
  have tv : (t:ℂ) ∈ vor A a := h.1.2
  have p : Points d u := points hd h.2 (by rw [← dist_eq_norm]; exact rp)
  have t_eq : (t:ℂ) = a + r • u := by
    unfold u r
    rw [dist_eq_norm,NormedSpace.norm_smul_normalize]
    ring
  have gt (s : ℝ) (hp : 0 < s) : ⟪d,a⟫ < ⟪d,a+s • u⟫ := by
    rw [inner_add_right,real_inner_smul_right]
    exact lt_add_of_pos_right _ (mul_pos hp (by linarith [p.dot]))
  have mem : (t:ℂ) ∈ wedge A d a := ⟨tv, by rw [t_eq]; exact gt _ rp⟩
  have ip := one_div_pos.mpr G.geo.pos
  have bm : a + (1/R) • u ∈ wedge A d a :=
    ⟨tiny_vor G ha (tiny_point p.unit _ ip.le).le,gt _ ip⟩
  let b : U A := ⟨_,sub_wedge bm⟩
  rcases lt_or_ge r (1/R) with lo | hi
  · rw [show v = b from Subtype.ext (ok.near ha lo)]
    exact ⟨mem,bm,u,b,p,rfl,bm,by rw [direct_refl]; exact .refl⟩
  rw [ok.fixed ⟨ht,fun {_} hx => hi.trans (tv _ hx)⟩]
  have up : r ≤ 2*R := (dist_le_norm_add_norm ..).trans
    (by linarith [G.geo.pos,G.geo.norm_le ha])
  exact ⟨mem,mem,u,b,p,rfl,bm,G.radial le_rfl hi up ha p.unit rfl t_eq
    convex_wedge sub_wedge bm mem (fun _ hz => hz.1)⟩

def cost (n : ℕ) := 2^n * 3 + (1 + 2^n * 3)

lemma patch (G : Setup A R K) (hd : ‖d‖ = 1) {clip : U A → U A}
    (ok : ∀ t, Clip R t (clip t)) (i : Option A) :
    Patch (fat A R) K (cost A.card) clip (cell R d i) := by
  rcases i with _|⟨a,ha⟩
  · exact patch_far G hd ok _ (by unfold cost;omega)
  intro x y hx hy
  obtain ⟨vx,cx,u,b,pu,eb,vb,legx⟩ := spoke G hd ha (ok x) hx
  obtain ⟨vy,cy,v,c,pv,ec,vc,legy⟩ := spoke G hd ha (ok y) hy
  refine ⟨_,convex_wedge,sub_wedge,vx,cx,vy,cy,?_⟩
  rw [← direct_trans convex_wedge sub_wedge cx vb cy,
      ← direct_trans convex_wedge sub_wedge vb vc cy]
  refine legx.symm_dir.trans ((Chain.one ?_).trans legy)
  have rp := G.geo.pos
  have ip := one_div_pos.mpr rp
  have one := G.geo.one_le
  have le := (div_le_one rp).mpr one
  have db : dist (b:ℂ) a = 1/R := by rw [eb,tiny_point pu.unit _ ip.le]
  refine G.hop_small (1/R) (by linarith) (by linarith) ?_
    (fun z hz => db.ge.trans (vb.1 z hz)) ?_
  · rw [dist_eq_norm] at db
    linarith [G.geo.norm_le ha,norm_le_norm_sub_add (b:ℂ) a]
  · rw [eb,ec,dist_add_left]
    exact (pu.dist_bound pv ip.le).trans (by linarith)

end Voronoi

open Curves Curves.Kernel Voronoi

/-- Polygonal path classes admit analytic disk chains through a
moderately enlarged core, with count controlled by puncture count alone
(per polygonal leg); relative margin controlled logarithmically. -/
public theorem chains_of_walk (B : ℕ) : ∃ c : ℕ,
    ∀ {A : Finset ℂ} {R K : ℝ}, Setup A R K → A.Nonempty → A.card ≤ B →
      ∀ {x y : U A} {n : ℕ} {p : πpath x y},
        InCore R x → InCore R y → Walk n p → Chain (fat A R) K (n*c) p := by
  obtain ⟨D,unit,cov⟩ := net
  refine ⟨D.card * (B+1) * cost B,?_⟩
  intro A R K G ne card x y n p hx hy hp
  choose clip ok using exists_clip G
  refine (Patch.walk _ (cover_cell G ne cov) (fun _ => closed_cell _)
    (fun j => patch G (unit _ j.1.prop) ok _) ((ok x).fixed hx) ((ok y).fixed hy) hp).mono ?_
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_coe,cost]
  gcongr

end OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Jet.Lens
