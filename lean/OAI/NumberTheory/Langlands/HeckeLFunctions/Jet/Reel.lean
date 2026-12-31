module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Splice
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig.One
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig.Follow
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.WireSys.MetricClosure

/-!
# Lofts over mosaic pairs, from simultaneous surface

A loft is the input geometry, before running the abstract jet calculation
(`Splice`, `Loft`). We need jet data for two legs. For each leg
we have to compare products to unary geometry. `pier` handles one leg;
then we get the loft; `Show` applies the calculation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED ArithmeticIntersections Arith Scope FundamentalCurve Tower
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {n : ℕ} (M : Mosaic T n)

open WireSys

variable [HorizontalAPI] [B.Valid] [T.Valid]

section
omit [B.Valid] [T.Valid]

abbrev peep (i : Fin n) : (booth (apex T)).Shift M.S :=
  ⟨M.incl.comp ((T.axis i).comp ((slit T).inv (slit_full T)))⟩

lemma peep_axis (i : Fin n) {X} (p : T.unary.pred X) :
    M.out ((peep M i).cut (slit T p)) = T.axis i p := by
  refine (M.round _).trans ?_
  exact congrArg _ ((slit T).inv_app _ p)

end

open Rig Vertical
variable [ActiveAPI] [Serre.Available.{0}]
  {A : T.Atlas} [A.Valid] [A.Unit] {D : Rig A}
  [BasedUniqueAPI]

private theorem pier (i : Fin n)
    (a : D.Aim starAxis (tint (apex T))) (ha : a.lens = eye) (s : D.Ready) :
    ∃ z : Stand M i, OpenShutter z.P ∧ Partner a.origin z.x := by
  let V := D.scene i
  have g := D.ok i
  let P : M.S.Paint V.R := ⟨V.F, (V.emb.inv (D.full i)).comp M.out⟩
  have read {X} (p : M.S.Cut X) : V.see (P.chip p) = M.out p := V.emb.app_inv (D.full i) _
  have full : P.emb.Surjective := by
    intro X w
    obtain ⟨p,h⟩ := M.full (V.see w)
    exact ⟨p, V.see_injective ((read p).trans h)⟩
  have hue {X} (p : M.S.Cut X) : P.hue p = T.d i (M.out p) :=
    (g.degree _).trans (congrArg _ (read p))
  let b : D.Aim i P :=
    ⟨BasedMap.id _, fun _ _ => rfl, M.out, M.full,
     fun p => (congrArg _ (BasedAddMap.id_cut _ _)).trans (read p), hue⟩
  let e : Unit ↪ Fin n := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim ..⟩
  let f := a.map.seq (D.raise e (x := starAxis) (y := i) rfl)
  have pose {X} (p : (booth (apex T)).Cut X) :
      M.out ((peep M i).cut p) = T.reindex e (a.lens p) := by
    obtain ⟨p,rfl⟩ := slit_full T p
    rw [peep_axis, ha, eye_slit, T.reindex_axis]
    rfl
  have c : Carries (tint _) P (peep M i) f.toBasedTMap := by
    intro X p
    apply V.see_injective
    rw [read, pose]
    refine (congrArg _ (a.map.toBasedAddMap.seq_cut _ _)).trans ?_
    erw [D.see e (x := starAxis) rfl, a.cut]
  let x : Port (tint (apex T)) P := ⟨peep M i, f.toBasedTMap, c⟩
  have gray : P.Gray := fun X => (g.seat.neutral_wire X).deg
  refine ⟨⟨_, g.coherent, P, gray, hue, x, fun p => peep_axis M i p⟩,
    ⟨g.dense, ?_, full⟩, ?_⟩
  · obtain ⟨e,_⟩ := T.exists_active i
    let := e.regular.complete
    exact M.out.complete (by rw [M.toWireLens.top]; exact Sub.metricClosed_top)
  · intro m hm
    have h : 0 < (m : ℝ) := by exact_mod_cast hm
    obtain ⟨w⟩ := s _ h
    exact ⟨_, _, _, a.adds, a.linked b ((apex T).horiz_good false).generates
      (fun _ p => ⟨p,rfl⟩) _ _ e rfl (fun _ p => c p) (fun _ p => pose p) w h⟩

theorem lofts [BasedLifts] (s : D.Ready) (r : SurfaceTheorem T) (i j : Fin n) (d : i ≠ j) :
    ∃ (x : Stand M i) (y : Stand M j),
      OpenShutter (tint (apex T)) ∧ OpenShutter x.P ∧ OpenShutter y.P ∧
      Orbit.Range x.x y.x ∧ Loft x.x y.x := by
  obtain ⟨a,ha⟩ := D.one r
  choose f o h using fun k => pier M k a ha s
  have full : (tint (apex T)).emb.Surjective := fun _ p => ⟨p,rfl⟩
  refine ⟨f i, f j, ⟨((apex T).horiz_good false).dense, ?_, full⟩,
    o i, o j, Stand.range f d, _, a.origin, D.wires, (D.ok _).scales, h i, h j⟩
  let : T.unary.Complete := (apex T).regular.complete
  have k : ((slit T).inv (slit_full T)).Surjective :=
    fun _ p => ⟨_,(slit T).inv_app _ p⟩
  exact ((slit T).inv (slit_full T)).complete (by
    rw [Emb.surjective_iff.mp k]
    exact Sub.metricClosed_top)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
