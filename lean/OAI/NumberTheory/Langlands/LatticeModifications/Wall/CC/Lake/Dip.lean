module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake
import OAI.NumberTheory.Langlands.AG.Specializes

/-!
# Rounded touch
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

open IsLocalRing

def airspace := ptMap X.P.sil.t ⁻¹' R.generic

lemma airspace_eq : airspace X = X.farm.param.sec.zeroSetᶜ := by
  ext x
  induction x using Pt.inductionField with
  | point K y =>
    exact (generic_point (temp X y) ⊥).trans (not_congr
      ((QC.Sec.zeroSet_field X.farm.param.sec y).symm))

lemma airspace_open : IsOpen (airspace X) := generic_open.preimage (continuous_ptMap _)

lemma airspace_dense : Dense (airspace X) := by
  convert X.sound.dense using 1
  ext x; cases x; rfl

variable {X}

lemma unit (x : X.P.space A) :
    IsUnit (X.farm.param.val x) ↔ IsUnit (temp X x) :=
  ⟨fun h => core.isUnit_of_proj _ h,fun h => h.map (CC.proj A)⟩

lemma airspace_pt (x : X.P.space A) :
    (∀ p, point x p ∈ airspace X) ↔ IsUnit (X.farm.param.val x) :=
  (generic_unit _).trans (unit x).symm

private lemma sprout_eq (t : R.Coord A) :
    f.sprout t = f.gnat t ^ (R.p ^ 10) := by
  apply (powMulEquiv _ (R.p ^ f.k)).injective
  change f.sprout t ^ f.P = _ ^ f.P
  rw [f.sprout_pow,← pow_mul,mul_comm, Fan.P,← pow_add]
  exact (f.gnat_pow t).symm


variable {p : X.P.space.Pt}

/-- Reach GP locally at a root. -/
lemma Calm.dip (w : Calm X) (root : X.farm.param.RootPoint p) :
    ∃ (a : X.farm.param.Touch) (y : Y X a.A.R),
      a.center = p ∧ (proj X).app y = a.x ∧
      ∀ r, CC.proj _ ((vec X).app y r) ∈ maximalIdeal _ := by
  obtain ⟨a,z,center,alg,rep,c,h⟩ := X.sound.rounded p root
  let pr := CC.proj a.A.R
  let t := temp X a.x
  let d := pr (f.gnat t)
  let I := maximalIdeal a.A.R
  have e : d ^ (R.p ^ f.g) = pr t := by rw [← map_pow,f.gnat_pow]
  have nz := a.hx
  change pr t ≠ 0 at nz
  have m : d ∈ I := by
    intro u
    exact zero_ne_one ((a.A.val_isUnit (e ▸ u.pow _ : IsUnit (pr t))).symm.trans a.norm)
  obtain ⟨b,hb,bm⟩ : ∃ b, pr (f.sprout t) = b * z.u ∧ b ∈ I := by
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show 2 ≤ R.p ^ 10 by
      have := (Fact.out : R.p.Prime).two_le
      exact this.trans (Nat.le_self_pow (by decide) _))
    refine ⟨d * (d^n * c), ?_, Ideal.mul_mem_right _ _ m⟩
    rw [sprout_eq,e,map_pow]
    change d ^ _ = _
    change d = _ at h
    rw [h,pow_add]; ring
  have bn : b ≠ 0 := by
    intro z
    apply nz
    rw [← f.sprout_pow t, map_pow,hb,z,zero_mul,zero_pow f.P_pos.ne']
  have := a.A.closed_perfect R.p
  have : CharP a.A.K R.p := charP_of_injective_algebraMap
    (algebraMap R.k a.A.K).injective _
  have sur : Function.Surjective pr :=
    (ConcreteCategory.bijective_of_isIso (core.proj R.p a.A.R)).2
  choose v hv using fun i j => sur (b ^ (f.b i:ℕ) * landCoord z i j)
  let v' := lace v
  have vec i j : pr (row v' i j) = b ^ (f.b i:ℕ) * landCoord z i j := by
    rw [row_lace]; exact hv i j
  have gen : (lake X).mem (a.x,v') := by
    rw [w.buoy a.A.ι a.A.inj _ (isUnit_iff_ne_zero.mpr (mt a.A.ι_eq_zero.mp nz)) v']
    convert (rep.map a.A.ι).scale (isUnit_iff_ne_zero.mpr (mt a.A.ι_eq_zero.mp bn)) using 1
    apply land_ext
    · exact (congrArg a.A.ι hb).trans (a.A.ι_mul ..)
    intro i j
    rw [landCoord_map,landCoord_scale,landCoord_map, beacon,landCoord_vec]
    refine (congrArg a.A.ι (vec i j)).trans ?_
    exact (a.A.ι_mul ..).trans (congrArg (· * _) (map_pow a.A.ι.hom ..))
  refine ⟨a, ⟨_,gen⟩,center,rfl,fun r => ?_⟩
  obtain ⟨i,j,rfl⟩ := each_peg r
  change pr (row v' i j) ∈ I
  rw [vec]
  exact I.mul_mem_right _ (I.pow_mem_of_mem bm _ (f.b i).2)

end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
