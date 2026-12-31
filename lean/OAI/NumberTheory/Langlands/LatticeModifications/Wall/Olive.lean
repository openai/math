module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Costume
public import OAI.NumberTheory.Langlands.AG.Wing.Foot
import OAI.NumberTheory.Langlands.MeadowIso

/-! # Plain layer emissions and footprint -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space

lemma line_power (G : Ground) {Z : Space G.k} [IsPerfect G.p Z]
    (f : Z ⟶ G.line) (n : ℕ+)
    (h : ∀ ⦃A⦄ (x : Z A), core.proj G.p A ((show G.Coord A from f.app x)^(n : ℕ)) = 0) :
    ∀ ⦃A⦄ (x : Z A), f.app x = (0 : G.Coord A) := by
  let t : Z ⟶ G.meadow Unit := {
    app x _ := (show G.Coord _ from f.app x)^(n : ℕ)
    naturality φ x := funext fun _ => by
      rw [f.naturality]
      exact (map_pow (core.map G.p φ).hom _ _).symm }
  let z : Z ⟶ G.meadow Unit := {
    app {_} _ _ := 0
    naturality φ _ := funext fun _ => (map_zero (core.map G.p φ).hom).symm }
  have e : t = z := by
    apply (cancel_mono (G.meadowPerf Unit)).mp
    apply perfection.hom_ext
    rw [Category.assoc,Category.assoc]
    refine Space.hom_ext fun A x => ?_
    rw [comp_app,comp_app (g:= G.meadowPerf Unit ≫ _), Ground.meadowPerf_app, Ground.meadowPerf_app]
    exact Prod.ext rfl (funext fun _ => (h x).trans (map_zero (core.proj G.p A).hom).symm)

  intro A x
  let a : G.Coord A := f.app x
  have ht : a ^ (n : ℕ) = 0 := congrArg (fun g => g.app x ()) e
  let m := G.p^(n : ℕ)
  have hm : (n : ℕ) < m := Nat.lt_pow_self (Fact.out : G.p.Prime).one_lt
  apply (powMulEquiv (G.Coord A) m).injective
  change a ^ m = (0 : G.Coord A) ^ m
  rw [zero_pow (by omega)]
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hm.le
  rw [hi,pow_add,ht,zero_mul]


namespace Shape

variable {R : Roster} (S : Shape R) (l : ℕ)

def olive : S.atlas l ⟶ (Layer.plain S l).space where
  app x := ((0 : R.Coord _),x)
  naturality φ _ := Prod.ext (map_zero (core.map R.p φ).hom).symm rfl

lemma olive_equivariant (T : Trait S) :
    (S.atlasAct l).Equivariant ((Layer.plain S l).reframe T) (S.olive l) := by
  apply Reframe.equivariant_mk (fun _ => T.input_zero)
  intro A a x h
  exact (Layer.plain S l).lift_congr (ha := h) (hq := allowed_zero _)
    (x := (S.olive l).app x) (hr := T.allowed _) T.input_zero.symm rfl rfl

instance : Mono (S.olive l) :=
  (Space.mono_iff_injective _).mpr fun _ _ _ e => congrArg Prod.snd e

def flam : (S.table l).perfection R.p ⟶ (Layer.plain S l).space :=
  inv (S.script l) ≫ S.olive l

instance : Mono (S.flam l) := by unfold flam; infer_instance


def clip (n : ℕ+) : (QC.unit (Layer.plain S l).space).Sec where
  eval {_} x := core.proj R.p _ ((show R.Coord _ from x.1) ^ (n : ℕ))
  naturality := by
    rintro A B x _ φ rfl
    exact (congrArg (fun g => g.hom ((show R.Coord A from x.1)^(n : ℕ))) (core.map_proj R.p φ)).symm.trans
      (congrArg (core.proj R.p B).hom (map_pow (core.map R.p φ).hom _ _))

lemma flam_foot {ι} {u : AG.Wing.Stem (S.table l) ι}
    (F : AG.Wing.Fire R.p u (Layer.plain S l).space)
    (n : ℕ+) (d : F.δ = S.clip l n) (s : F.sp = S.flam l)
    (perf : IsPerfect R.p (Layer.plain S l).space) : F.Foot where
  total := perf
  mono := s ▸ inferInstanceAs (Mono (S.flam l))
  lift := by
    intro Z _ f h
    rw [d] at h
    have a := line_power R.toGround (f ≫ (Layer.plain S l).t) n
      (fun _ x => congrArg (fun g => g.eval x) h)
    let g : Z ⟶ S.atlas l := f ≫ (Layer.plain S l).base
    refine ⟨g ≫ S.script l, ?_⟩
    rw [s,flam,Category.assoc,IsIso.hom_inv_id_assoc]
    exact Space.hom_ext fun _ x => Prod.ext (a x).symm rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
