module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Field
public import OAI.NumberTheory.Langlands.AG.ValEnv

/-!
# Piloting a model

A pilot supplies just the data used to evaluate at an observation
layer: the bare atlas point and a mark of its reduction. In particular
these are independent of tags.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG CategoryTheory

namespace Ground

variable (G : Ground)

abbrev home : G.Alg := CommAlgCat.of G.k G.k

instance : PerfectRing G.home G.p := by
  change PerfectRing G.k G.p
  infer_instance

end Ground

namespace FieldOver

variable {G : Ground} (F : FieldOver G)

abbrev ring : G.Alg := CommAlgCat.of G.k (unitBall F.K)
def red : F.ring ⟶ G.home := CommAlgCat.ofHom F.residue

variable {d : ℝ}

/-- Normalized valuation environment. -/
def valEnv (hd : 0 < d) : ValEnv G.k where
  R := F.ring
  K := CommAlgCat.of G.k F.K
  ι := CommAlgCat.ofHom (IsScalarTower.toAlgHom G.k (unitBall F.K) F.K)
  field := Field.toIsField F.K
  inj := Subtype.val_injective
  val x := -Real.log ‖(x : F.K)‖ / d
  val_mul {x y} hx hy := by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
    ring
  mem {x} _ := by
    rw [le_div_iff₀ hd, zero_mul, neg_nonneg,
      Real.log_nonpos_iff (norm_nonneg _)]
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨a,rfl⟩; exact a.2⟩

end FieldOver

variable {R : Roster}

/-- Bare observation data. -/
@[ext]
structure Pilot (S : Shape R) (F : FieldOver R.toGround) where
  data : S.atlas ⊤ F.ring
  badge : Badge S R.home
  red : (S.atlas ⊤).map F.red data = badge.data

variable {S : Shape R} {F : FieldOver R.toGround} {D : Setting R}

namespace Pilot

instance : MulAction R.JAll (Pilot S F) where
  smul j p := ⟨p.data,j • p.badge,p.red⟩
  one_smul _ := Pilot.ext rfl (one_smul ..)
  mul_smul _ _ _ := Pilot.ext rfl (mul_smul ..)

@[simp] lemma smul_data (j : R.JAll) (p : Pilot S F) : (j • p).data = p.data := rfl
@[simp] lemma smul_badge (j : R.JAll) (p : Pilot S F) : (j • p).badge = j • p.badge := rfl

end Pilot

namespace Reading

variable {O : Layer S}

/-- Candidate for reading on a layer. -/
structure Arrived (r : Reading D O) (t : unitBall F.K)
    (p : Pilot S F) (d : D.Stone) (x : O.space F.ring) : Prop where
  param : core.proj R.p _ (O.t.app x) = (t : F.ring)
  data : O.base.app x = (S.forget le_top).app p.data
  pick : O.space.map F.red x = O.spIncl.app (r.pick p.badge.inspector d)

lemma arrived_smul_iff (r : Reading D O) (t : unitBall F.K)
    (p : Pilot S F) (d : D.Stone) (x : O.space F.ring) (j : R.JAll) :
    r.Arrived t (j • p) d x ↔ r.Arrived t p (MulOpposite.op j • d) x := by
  constructor
  · intro h
    exact ⟨h.param,h.data,by rw [h.pick,Pilot.smul_badge,Badge.smul_inspector,r.shift]⟩
  · intro h
    exact ⟨h.param,h.data,by rw [h.pick,Pilot.smul_badge,Badge.smul_inspector,r.shift]⟩

end Reading

namespace Model

variable {O : Layer S} {T : Trait S}

def Arrived (M : Model O T) (r : Reading D O) (t : unitBall F.K)
    (p : Pilot S F) (d : D.Stone) (x : M.space F.ring) : Prop :=
  r.Arrived t p d (M.map.app x)

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
