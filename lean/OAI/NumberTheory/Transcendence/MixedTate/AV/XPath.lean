module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Path logarithms

The increment `pathLog p` of a path in an algebraic group is
the net displacement in the exponential covering space.
It classifies paths rel endpoints (`homotopic_iff_log`).
The group need not be connected.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Topology
open scoped unitInterval
variable {S T : Scheme.{0}} {G H : AGp S} {s : S.pt ℂ} [ExpTheory]

lemma coveringExp (G : AGp S) (s : S.pt ℂ) :
    IsCoveringMap (G.exp s) := by
  let e := G.exp s
  have hq : IsQuotientMap e.rangeRestrict :=
    ((G.isOpenMap_exp s).subtype_mk _).isQuotientMap
      ((G.continuous_exp s).subtype_mk _) Set.rangeFactorization_surjective
  have hc : IsCoveringMap e.rangeRestrict :=
    (hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom (by
      rw [AddMonoidHom.ker_rangeRestrict]; exact G.isDiscrete_lattice s)).isCoveringMap
  intro x
  by_cases h : x ∈ Set.range e
  · exact IsCoveringMapOn.of_isCoveringMap_subtype (G.isClopen_range_exp s).isOpen
      (fun _ => Set.mem_range_self _) hc x h
  · refine .to_isEvenlyCovered_preimage (.of_preimage_eq_empty Empty
      ((G.isClopen_range_exp s).compl.isOpen.mem_nhds h) ?_)
    exact Set.eq_empty_of_forall_notMem fun i hi => hi ⟨i, rfl⟩

lemma coveringAddExp (x : G.pt s) :
    IsCoveringMap (fun v => x + G.exp s v) :=
  (coveringExp G s).homeomorph_comp (Homeomorph.addLeft x)

variable {x y z : G.pt s}

def pathLiftLog (p : Path x y) : C(I, G.Lie s) :=
  (coveringAddExp x).liftPath p.toContinuousMap 0 (p.source.trans (by simp))

def pathLog (p : Path x y) : G.Lie s := pathLiftLog p 1

@[simp] lemma pathLiftLog_zero (p : Path x y) : pathLiftLog p 0 = 0 :=
  IsCoveringMap.liftPath_zero _ _ _ (p.source.trans (by simp))

@[simp] lemma pathLiftLog_one (p : Path x y) : pathLiftLog p 1 = pathLog p := rfl

lemma add_exp_pathLiftLog (p : Path x y) (t : I) :
    x + G.exp s (pathLiftLog p t) = p t :=
  congrFun ((coveringAddExp x).liftPath_lifts p.toContinuousMap 0
    (p.source.trans (by simp))) t

lemma add_exp_pathLog (p : Path x y) : x + G.exp s (pathLog p) = y :=
  (add_exp_pathLiftLog p 1).trans p.target

@[simp] lemma exp_pathLog (p : Path x y) : G.exp s (pathLog p) = y - x :=
  eq_sub_of_add_eq' (add_exp_pathLog p)

@[simp] lemma pathLog_mem_lattice (p : Path x x) : pathLog p ∈ G.lattice s := by
  rw [mem_lattice, exp_pathLog, sub_self]

lemma pathLiftLog_eq {p : Path x y} {f : I → G.Lie s}
    (hc : Continuous f) (h0 : f 0 = 0)
    (hf : ∀ t, x + G.exp s (f t) = p t) :
    ⇑(pathLiftLog p) = f :=
  (((coveringAddExp x).eq_liftPath_iff (γ := p.toContinuousMap) (e := 0)
      (p.source.trans (by simp))).mpr ⟨hc, funext hf, h0⟩).symm

lemma pathLog_eq {p : Path x y} {f : I → G.Lie s}
    (hc : Continuous f) (h0 : f 0 = 0)
    (hf : ∀ t, x + G.exp s (f t) = p t) :
    pathLog p = f 1 :=
  congrFun (pathLiftLog_eq hc h0 hf) 1

lemma pathLog_eq_sub {p : Path x y} {f : I → G.Lie s}
    (z : G.pt s) (hc : Continuous f)
    (hf : ∀ t, z + G.exp s (f t) = p t) :
    pathLog p = f 1 - f 0 := by
  apply pathLog_eq (f := fun t => f t - f 0) (hc.sub (continuous_const (y := f 0))) (sub_self _)
  intro t
  simp only [map_sub]
  calc
    _ = (z + G.exp s (f 0)) + _ := by rw [hf, p.source]
    _ = p t := by rw [add_assoc, add_sub_cancel, hf]

lemma pathLog_eq_sub_of_exp {p : Path x y} {f : I → G.Lie s}
    (hc : Continuous f) (hf : ∀ t, G.exp s (f t) = p t) :
    pathLog p = f 1 - f 0 :=
  pathLog_eq_sub 0 hc (by simpa using hf)

theorem homotopic_iff_log {p q : Path x y} :
    p.Homotopic q ↔ pathLog p = pathLog q := by
  constructor
  · intro h
    exact (coveringAddExp x).liftPath_apply_one_eq_of_homotopicRel h 0 _ _
  intro h
  let P : Path (0 : G.Lie s) (pathLog p) := ⟨pathLiftLog p, pathLiftLog_zero _, rfl⟩
  let Q : Path (0 : G.Lie s) (pathLog p) := ⟨pathLiftLog q, pathLiftLog_zero _, h.symm⟩
  let F : C(G.Lie s, G.pt s) := ⟨_, (coveringAddExp x).continuous⟩
  have e0 : x = F 0 := by simp [F]
  have e1 : y = F (pathLog p) := (add_exp_pathLog p).symm
  have H := ((SimplyConnectedSpace.paths_homotopic P Q).map F).pathCast e0 e1
  have hp : ((P.map F.continuous).cast e0 e1) = p := Path.ext (funext (add_exp_pathLiftLog p))
  have hq : ((Q.map F.continuous).cast e0 e1) = q := Path.ext (funext (add_exp_pathLiftLog q))
  rwa [hp, hq] at H

/-! ### Operations -/

@[simp] lemma pathLog_cast {x' y' : G.pt s} (p : Path x y) (hx : x' = x) (hy : y' = y) :
    pathLog (p.cast hx hy) = pathLog p := by
  cases hx; cases hy; rfl

lemma pathLog_congr {x' y' : G.pt s} {p : Path x y} {q : Path x' y'} (h : ∀ t, p t = q t) :
    pathLog p = pathLog q := by
  obtain rfl : x = x' := by simpa using h 0
  obtain rfl : y = y' := by simpa using h 1
  rw [Path.ext (funext h)]

@[simp] lemma pathLog_refl (x : G.pt s) : pathLog (Path.refl x) = 0 :=
  pathLog_eq (f := fun _ => 0) continuous_const rfl (by simp)

@[simp] lemma pathLog_symm (p : Path x y) : pathLog p.symm = -pathLog p := by
  rw [pathLog_eq_sub (f := fun t => pathLiftLog p (unitInterval.symm t)) x
    (by fun_prop) (fun t => add_exp_pathLiftLog p _)]
  simp

@[simp] lemma pathLog_trans (p : Path x y) (q : Path y z) :
    pathLog (p.trans q) = pathLog p + pathLog q := by
  let P : Path 0 (pathLog p) := ⟨pathLiftLog p, pathLiftLog_zero _, rfl⟩
  let Q : Path (pathLog p) (pathLog p + pathLog q) :=
    ⟨⟨fun t => pathLog p + pathLiftLog q t, by fun_prop⟩, by simp, rfl⟩
  refine (pathLog_eq (P.trans Q).continuous (Path.source _) ?_).trans (Path.target _)
  intro t
  rw [Path.trans_apply, Path.trans_apply]
  have hq (t) : x + G.exp s (Q t) = q t := by
    change x + G.exp s (_ + _) = _
    rw [map_add, ← add_assoc, add_exp_pathLog, add_exp_pathLiftLog]
  split
  · exact add_exp_pathLiftLog p _
  · exact hq _

lemma pathLog_add_of_eq {x' y' u v : G.pt s} (p : Path x y) (q : Path x' y')
    {r : Path u v} (h : ∀ t, r t = p t + q t) :
    pathLog r = pathLog p + pathLog q := by
  obtain rfl : u = x + x' := by simpa using h 0
  apply pathLog_eq (f := fun t => pathLiftLog p t + pathLiftLog q t) (by fun_prop) (by simp)
  intro t
  rw [map_add, add_add_add_comm, add_exp_pathLiftLog, add_exp_pathLiftLog, h]

lemma pathLog_map_addHom {G' : AGp T} {t : T.pt ℂ} (f : G.pt s →+ G'.pt t)
    (d : G.Lie s →+ G'.Lie t) (hf : Continuous f) (hd : Continuous d)
    (h : ∀ v, f (G.exp s v) = G'.exp t (d v)) (p : Path x y) :
    pathLog (p.map hf) = d (pathLog p) := by
  apply pathLog_eq (f := fun t => d (pathLiftLog p t)) (hd.comp (by fun_prop)) (by simp)
  intro t
  rw [← h, ← map_add, add_exp_pathLiftLog]
  rfl

@[simp] lemma pathLog_add {x' y' : G.pt s} (p : Path x y) (q : Path x' y') :
    pathLog (p.add q) = pathLog p + pathLog q :=
  pathLog_add_of_eq p q (fun _ => rfl)

@[simp] lemma pathLog_pt (f : G ⟶ H) (p : Path x y) :
    pathLog (p.map (continuous_pt f s)) = f.d s (pathLog p) :=
  pathLog_map_addHom _ (f.d s).toAddMonoidHom _
    (f.d s).continuous_of_finiteDimensional (pt_exp f) p

section
variable {G' : AGp T} {u : S ⟶ T} {t : T.pt ℂ}

@[simp] lemma pathLog_cart (a : Cart u G G') (e : u.pt s = t) (p : Path x y) :
    pathLog (p.map (a.continuous_pt e)) = a.d e (pathLog p) :=
  pathLog_map_addHom (a.pt e).toAddMonoidHom (a.d e).toLinearMap.toAddMonoidHom
    (a.continuous_pt e) (a.d e).toLinearMap.continuous_of_finiteDimensional (a.pt_exp e) p

@[simp] lemma pathLog_cart_symm {x' y' : G'.pt t} (a : Cart u G G')
    (e : u.pt s = t) (p : Path x' y') :
    pathLog (p.map (a.continuous_symm_pt e)) = (a.d e).symm (pathLog p) :=
  pathLog_map_addHom (a.pt e).symm.toAddMonoidHom (a.d e).symm.toLinearMap.toAddMonoidHom
    (a.continuous_symm_pt e) (a.d e).symm.toLinearMap.continuous_of_finiteDimensional
    (a.symm_pt_exp e) p
end

/-! ### Straight-line representatives -/

/-- A path in the group straight upstairs. -/
def straight (x y : G.pt s) (v : G.Lie s) (e : G.exp s v = y - x) : Path x y :=
  ⟨⟨fun t => x + G.exp s (t.val • v), by fun_prop⟩, by simp, by simp [e]⟩

lemma straight_apply (x y : G.pt s) (v : G.Lie s) (e : G.exp s v = y - x) (t : I) :
    straight x y v e t = x + G.exp s (t.val • v) := rfl

@[simp] lemma pathLog_straight (x y : G.pt s) (v : G.Lie s) (e : G.exp s v = y - x) :
    pathLog (straight x y v e) = v := by
  rw [pathLog_eq (f := fun t => t.val • v) (by fun_prop) (by simp)
    (fun _ => (straight_apply ..).symm)]
  simp

lemma homotopic_straight (p : Path x y) :
    p.Homotopic (straight x y (pathLog p) (exp_pathLog p)) :=
  homotopic_iff_log.mpr (pathLog_straight ..).symm

lemma pathConnected_pt (G : AGp S) (s : S.pt ℂ) [PreconnectedSpace (G.pt s)] :
    PathConnectedSpace (G.pt s) where
  nonempty := ⟨0⟩
  joined x y := by
    obtain ⟨v,h⟩ := surjective_exp G s (y - x)
    exact ⟨straight x y v h⟩

lemma Good.pathConnected (h : G.Good) (s : S.pt ℂ) : PathConnectedSpace (G.pt s) :=
  have := h.connected s
  pathConnected_pt _ _

/-! ### Loops -/

/-- The exponential loop at the identity. -/
def expLoop (v : G.lattice s) : Path (0 : G.pt s) 0 :=
  straight 0 0 v ((mem_lattice.mp v.property).trans (sub_self _).symm)

lemma expLoop_apply (v : G.lattice s) (t : I) :
    expLoop v t = G.exp s (t.val • (v : G.Lie s)) :=
  zero_add _

@[simp] lemma pathLog_expLoop (v : G.lattice s) :
    pathLog (expLoop v) = v :=
  pathLog_straight ..

/-- The increment, as a lattice element. -/
def loopLog (p : Path x x) : G.lattice s := ⟨pathLog p, pathLog_mem_lattice p⟩

@[simp] lemma coe_loopLog (p : Path x x) : (loopLog p : G.Lie s) = pathLog p := rfl

@[simp] lemma loopLog_expLoop (v : G.lattice s) : loopLog (expLoop v) = v :=
  Subtype.ext (pathLog_expLoop v)

lemma homotopic_expLoop (p : Path (0 : G.pt s) 0) :
    p.Homotopic (expLoop (loopLog p)) :=
  homotopic_straight p

@[simp] lemma loopLog_cast (p : Path x x) (e : y = x) :
    loopLog (p.cast e e) = loopLog p := by cases e; rfl

lemma loopLog_congr {p : Path x x} {q : Path y y} (h : ∀ t, p t = q t) :
    loopLog p = loopLog q :=
  Subtype.ext (pathLog_congr h)

end OAI.NumberTheory.Transcendence.AGp
