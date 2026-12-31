module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Test
import OAI.NumberTheory.Langlands.AG.ValEnv.Extend
import OAI.NumberTheory.Langlands.AG.HeightTransport

/-! # Testing the recipe at algebraically closed valued fields -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Wall

section
variable {k : Type} [Field k] {X : Space k} {G : GD X} {t : Parameter G} {B : ValEnv k}

private abbrev boost (a : t.Touch) (e : a.A.Ext B) : t.Touch where
  A := B
  x := X.map e.r a.x
  hx := by rw [← t.map]; exact e.ne_r a.hx
  norm := by rw [← t.map, e.val_r a.hx, a.norm]

private lemma eval_boost (a : t.Touch) (e : a.A.Ext B) :
    (boost a e).eval = a.eval :=
  LinearMap.ext fun d => ((VHeight.regular_ofDivR d).ext e _ a.hx (boost a e).hx).symm

private lemma center_boost {A : ValEnv k} (e : A.Ext B) (x : X A.R) :
    B.center (X.map e.r x) = A.center x := by
  rw [ValEnv.center, point_map]
  change point x _ = point x _
  congr 1
  have := e.isLocal_r
  ext x
  exact not_congr (isUnit_map_iff e.r.hom.toRingHom x)

/-- For single-touch conditions in a Survey. -/
public lemma exists_closed_touch (a : t.Touch) :
    ∃ b : t.Touch, IsAlgClosed b.A.K ∧ b.eval = a.eval ∧
      ∀ {Y : Space k} (f : X ⟶ Y), b.A.center (f.app b.x) = a.A.center (f.app a.x) := by
  obtain ⟨B, ⟨e⟩, hc⟩ := a.A.extend_algClosed
  exact ⟨boost a e, hc, eval_boost _ _, fun f =>
    (congrArg B.center (f.naturality e.r a.x)).trans (center_boost ..)⟩

end

attribute [local instance_reducible] Roster.duo
namespace Juniper
open Shape

variable {R : Roster} {S : Shape R} {O : Layer S} {P : Layer S.duo}
    {f : Fan S} {X : Farm O} {X' : Farm P}
    {J : f.Jib} {π : X.space ⟶ O.space} {π' : X'.space ⟶ P.space}
    {view : X.space ⟶ f.yacht}
    {b : Badge S (baseAlg R.k)} {p : O.space.Pt} {p' : P.space.Pt}
    (q : Juniper J X X' π π' view b p p')
    {B : ValEnv R.k} (e : q.a.A.Ext B)

local instance {A : R.Alg} {l : ℕ∞} : Group (S.atlas l A) :=
  inferInstanceAs (Group (S.Matrices _))

private lemma natural {l : ℕ∞} (c : Bool) (x : S.duo.atlas l _) :
    side c ((S.duo.atlas l).map e.r x) = (S.atlas l).map e.r (side c x) := rfl

private lemma natural_mul {l : ℕ∞} (x y : S.atlas l _) :
    (S.atlas l).map e.r (x*y) = (S.atlas l).map e.r x * (S.atlas l).map e.r y := by
  exact map_mul (Matrices.map _) _ _

private lemma coeff_map (j) :
    ((q.e j).map e.r rfl).coeff ((J.v j).eval _) =
      e.r ((q.e j).coeff ((J.v j).eval q.u)) := by
  rw [← (q.e j).coeff_map e.r rfl, (J.v j).naturality]

private def up : Juniper J X X' π π' view b p p' where
  a := boost q.a e
  y := X'.space.map e.r q.y
  hy := (boost q.a' e).hx
  norm_y := (boost q.a' e).norm
  same := (X.t.naturality e.r _).trans
    ((congrArg (R.line.map e.r) q.same).trans (X'.t.naturality e.r _).symm)
  through := (congrArg B.center (π.naturality e.r _)).trans ((center_boost ..).trans q.through)
  through' := (congrArg B.center (π'.naturality e.r _)).trans ((center_boost ..).trans q.through')
  u := f.yachtOpen.space.map e.r q.u
  eq_u := (view.naturality e.r _).trans
    ((congrArg (f.yacht.map e.r) q.eq_u).trans (f.yachtOpen.ι.naturality ..).symm)
  z := (R.meadow S.Rung).map e.r q.z
  plumb := ((π ≫ O.base).naturality e.r _).trans
    ((congrArg ((S.atlas _).map e.r) q.plumb).trans ((riser _).naturality e.r _).symm)
  left := by rw [Hom.naturality, natural, q.left, Hom.naturality]
  right := by
    rw [Hom.naturality, natural, q.right, J.delta.naturality, Hom.naturality, Hom.naturality]
    exact natural_mul q e _ _
  origin := (center_boost ..).trans q.origin
  delta := (congrArg B.center (J.delta.naturality e.r _)).trans ((center_boost ..).trans q.delta)
  e j := (q.e j).map e.r rfl
  nonzero j := by rw [coeff_map]; exact e.ne_r (q.nonzero j)

private lemma depth_up (j) : (up q e).depth j = q.depth j := by
  change B.val (B.ι (((q.e j).map e.r rfl).coeff ((J.v j).eval _))) = _
  rw [coeff_map]
  exact e.val_r (q.nonzero j)

/-- For the paired condition in a Survey. -/
public lemma compare_of_closed
    {t : Ticket X} {t' : Ticket X'} {C : ℚ} {k : S.Panel → ℚ}
    (h : ∀ r : Juniper J X X' π π' view b p p', IsAlgClosed r.a.A.K →
      r.a.eval t.D = r.a'.eval t'.D ∧
      (0 < r.a.eval t.D → r.a'.eval t'.fee - r.a.eval t.fee =
        C + ∑ j, (k j : ℝ) * r.depth j)) :
    q.a.eval t.D = q.a'.eval t'.D ∧
      (0 < q.a.eval t.D → q.a'.eval t'.fee - q.a.eval t.fee =
        C + ∑ j, (k j : ℝ) * q.depth j) := by
  obtain ⟨K, ⟨g⟩, hc⟩ := q.a.A.extend_algClosed
  rw [← show (up q g).a.eval = _ from eval_boost _ _,
    ← show (up q g).a'.eval = _ from eval_boost q.a' g, ← funext (depth_up q g)]
  exact h _ hc

end Juniper
end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
