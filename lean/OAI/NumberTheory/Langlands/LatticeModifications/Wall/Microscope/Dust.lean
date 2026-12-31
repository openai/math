module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope.View
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FlatArc
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc
import OAI.NumberTheory.Langlands.Witt.BracketTheory

/-! A precision for local adapters -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope

open AlgebraicGeometry.Langlands ArithmeticGeometry.Langlands

open Exchange _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground} {F : FieldOver G} {X Y Z : Slip F.K}

abbrev Q (X : Slip F.K) := F.perf X
abbrev res (f : X →ₐ[F.K] Y) : Osc.Hom (Q X) (Q Y) := F.mapPerf f

lemma res_comp (f : X →ₐ[F.K] Y) (g : Y →ₐ[F.K] Z) :
    res (g.comp f) = (res g).comp (res f) :=
  Osc.Hom.ext (AlgHom.ext (Ban.map_comp f g))

lemma res_id : res (AlgHom.id F.K X) = Osc.Hom.id (Q X) :=
  Osc.Hom.ext (AlgHom.ext Ban.map_id)

open _root_.WittVector (teichmuller)

/-- A topologically nilpotent precision with which p looks like the tag modulo its square. -/
structure Dust (F : FieldOver G) where
  t : Tag G.p F.K
  q : F.osc.ball
  pos : 0 < ‖q‖
  small : ∃ s : ℝ, 0 < s ∧ Deep G.p q s
  dvd : (teichmuller G.p q)^2 ∣ G.p - t.α

namespace Dust

variable (d : Dust F)

/-- Image of q. -/
def root (X : Slip F.K) : (Q X).ball := X.includeBall d.q

def r (X : Slip F.K) : (Q X).W := teichmuller G.p (d.root X)

def t0 (X : Slip F.K) : (Q X).W := ((Q X).tag d.t).α

lemma dvd_X (X : Slip F.K) : d.r X ^ 2 ∣ G.p - d.t0 X := by
  have := map_dvd (Q X).incl.w d.dvd
  rw [map_pow,map_sub,map_natCast, Osc.Hom.w,WittVector.map_teichmuller] at this
  exact this

lemma root_map (f : X →ₐ[F.K] Y) : (res f).ball (d.root X) = d.root Y :=
  Slip.map_include ..

lemma r_map (f : X →ₐ[F.K] Y) : (res f).w (d.r X) = d.r Y := by
  rw [r,Osc.Hom.w,WittVector.map_teichmuller,d.root_map]
  rfl

lemma t0_map (f : X →ₐ[F.K] Y) : (res f).w (d.t0 X) = d.t0 Y :=
  Osc.Hom.w_tag ..

lemma norm_root (X : Slip F.K) : ‖d.root X‖ = ‖d.q‖ :=
  norm_algebraMap' (Q X).B d.q.val

lemma unit_root (X : Slip F.K) : IsUnit (d.root X).val :=
  IsUnit.map (algebraMap F.K (Q X).B) (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp d.pos))

lemma unit_r (X : Slip F.K) : IsUnit (WB.of (d.r X)) := by
  rw [r,WB.of_teichmuller]
  exact (d.unit_root X).map _

lemma norm_r (X : Slip F.K) : ‖WB.of (d.r X)‖ < 1 := by
  obtain ⟨_,hs,h⟩ := d.small
  rw [r,WB.of_teichmuller, WB.norm_teich]
  exact (d.norm_root X).trans_lt (h.norm_le.trans_lt (by
    rw [← pRad_zero G.p]; exact pRad_lt_pRad.mpr hs))

lemma jac (X : Slip F.K) : d.r X ∈ Ideal.jacobson ⊥ := by
  obtain ⟨_,hs,h⟩ := d.small
  exact bracket_le_jacobson hs (teichmuller_mem_bracket.mpr ((d.norm_root X).le.trans h.norm_le))

theorem of_tag (t : Tag G.p F.K) : ∃ d : Dust F, d.t = t := by
  obtain ⟨s,hs,h⟩ := t.deep
  have hp : 0 < Real.log G.p :=
    Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))
  obtain ⟨r,hr₀,hr⟩ := exists_rat_btwn (show 0 < (s / Real.log G.p) / 2 by positivity)
  let q := F.scale r
  have qp := norm_pos_iff.mpr (F.scale_ne_zero r)
  have hq : ‖q‖ < 1 := by
    rw [F.norm_scale,← pRad_zero G.p]
    exact pRad_lt_pRad.mpr hr₀
  refine ⟨⟨t,⟨q,hq.le⟩,qp,⟨_,hr₀,(F.norm_scale r).le⟩,?_⟩,rfl⟩
  have b : ‖WB.of ((G.p : WittVector _ _) - t.α)‖ ≤ ‖q‖ ^ 2 := by
    rw [map_sub,norm_sub_rev,← map_sub,F.norm_scale,pow_two,← pRad_add]
    exact (WB.deep_of.mpr h).norm_le.trans (pRad_lt_pRad.mpr (by linarith)).le
  obtain ⟨y,hy⟩ := (WB.norm_le_one_iff
    (WB.teich _ ((q^2)⁻¹) * WB.of ((G.p : WittVector _ _) - t.α))).mp (by
    apply (norm_mul_le ..).trans
    rw [WB.norm_teich,norm_inv,norm_pow,inv_mul_le_iff₀ (pow_pos qp 2),mul_one]; exact b)
  refine ⟨y,WB.of_injective ?_⟩
  rw [map_mul,map_pow,WB.of_teichmuller,hy,← mul_assoc,← map_pow,← map_mul]
  simp [q,F.scale_ne_zero r]
