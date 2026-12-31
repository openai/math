module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Rational
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings

/-!
# Residual centers and stabilizers

In the shallow well constructions of §40 we use center strings at
the residue field. Extend to the residual scene by scalar extension.
The stabilizer is computed entirely on the residue string; in
particular, no shrinkage with well depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.OAI.NumberTheory.Langlands.Witt

namespace FieldOver

variable {G : Ground} (F : FieldOver G)

def radioHom (P : Profile G.n G.E) :
    Tags.Hom (Tags.rational G.p P G.σ G.k)
      (Tags.ofTag P G.σ fun _ ↦ Tag.residual G.p F.K) :=
  let f := Tags.rationalHom G.p P G.σ (algebraMap G.k (unitBall F.K))
  Tags.Hom.comp {
    base := .id _
    ambient := Witt.Frame.of
    square _ := rfl
    tag _ := rfl
    perm := rfl
    frobA _ := rfl
    frob _ := (Witt.Frame.frob_of _).symm
  } f

variable {P : Profile G.n G.E}

def radio (u : (Tags.rational G.p P G.σ G.k).String) :=
  u.map (F.radioHom P)

end FieldOver

namespace Ground
variable (G : Ground) {P : Profile G.n G.E}

/-- Residual action. -/
def traj (j : G.J) (u : (Tags.rational G.p P G.σ G.k).String) :=
  u.shift (J.gauge j) (J.fixed j)

variable (u : (Tags.rational G.p P G.σ G.k).String)

lemma traj_one : G.traj 1 u = u := by
  refine Tags.String.ext (funext fun i ↦ ?_) rfl
  change J.gauge (1 : G.J) • u.lat i = _
  rw [map_one, one_smul]

lemma traj_mul (j j' : G.J) :
    G.traj (j * j') u = G.traj j (G.traj j' u) := by
  refine Tags.String.ext (funext fun i ↦ ?_) rfl
  change J.gauge (j * j') • u.lat i = _
  rw [map_mul, mul_smul]; rfl

def radioStab : Subgroup G.J where
  carrier := {j | G.traj j u = u}
  one_mem' := G.traj_one u
  mul_mem' {j j'} (h : G.traj j u = u) (h' : G.traj j' u = u) :=
    (G.traj_mul u j j').trans (by rw [h',h])
  inv_mem' {j} (h : G.traj j u = u) := by
    change G.traj j⁻¹ u = u
    have := G.traj_mul u j⁻¹ j
    rw [inv_mul_cancel,traj_one,h] at this
    exact this.symm

end Ground

namespace FieldOver
variable {G : Ground} (F : FieldOver G) {P : Profile G.n G.E}

lemma radioHom_gauge (j : G.J) :
    Gauge.map (F.radioHom P).ambient (J.gauge j) = F.gauge j := rfl

lemma radio_traj (j : G.J) (u : (Tags.rational G.p P G.σ G.k).String) :
    F.radio (G.traj j u) = F.shift _ j (F.radio u) := by
  refine Tags.String.ext (funext fun i ↦ ?_) rfl
  obtain ⟨g,hg⟩ := Coset.mk_surjective (u.lat i)
  change (F.radioHom P).coset (J.gauge j • u.lat i) =
    F.gauge j • (F.radioHom P).coset (u.lat i)
  rw [← hg]
  apply congrArg (Coset.mk _) (show Gauge.map (F.radioHom P).ambient (J.gauge j * g) = _ from
    (map_mul ..).trans (by rw [radioHom_gauge]))

end FieldOver
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
