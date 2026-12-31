module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.RecipePalette
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Paint
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Latch and compatibility

Use a commutator to show that a latched flag, extended to the full
alphabet with a cold fresh axis, is invariant under a shear (hook).
Then add keep tags and a bare score, along with a hot fresh axis,
also invariant. Opposite temperatures cancel.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity Lab

section

variable {S : Static} (X : Screen S) {A B D : Alphabet}

private theorem port_prod {A' B' : Alphabet} (g : A.Gate A') (h : B.Gate B') :
    (g.prod h).port = g.port.prod h.port := rfl

/-- Reposition two letters to the front. -/
private def skip (A B D : Alphabet) : Gate (A.prod (B.prod D)) ((A.prod D).prod B) :=
  ((Gate.refl A).prod (.swap B D)).trans (Gate.assoc A D B).symm

private theorem run_skip (F : X.Flag A) (G : S.Flag B) (H : S.Flag D) :
    X.run (skip A B D).port (X.adjoin F (S.screen.adjoin G H)) =
      X.adjoin (X.adjoin F H) G := by
  rw [skip, Port.port_trans, Rack.run_trans, port_prod, X.run_prod_adjoin,
    Port.port_refl, Rack.run_refl, S.swap_adjoin, ← X.assoc_adjoin, Rack.run_port_symm]

private def first (U : Gate (A.prod B) (A.prod B)) (D : Alphabet) :
    Gate (A.prod (B.prod D)) (A.prod (B.prod D)) :=
  ((Gate.assoc _ _ _).symm.trans (U.prod (.refl D))).trans (Gate.assoc _ _ _)

private def middle (W : Gate (A.prod D) (A.prod D)) (B : Alphabet) :
    Gate (A.prod (B.prod D)) (A.prod (B.prod D)) :=
  ((skip _ _ _).trans (W.prod (.refl B))).trans (skip _ _ _).symm

private theorem commutator (F : X.Flag A) (G : S.Flag B) (H : S.Flag D)
    (U : Gate (A.prod B) (A.prod B)) (V : Gate (B.prod D) (B.prod D))
    (W : Gate (A.prod D) (A.prod D))
    (hU : X.run U.port (X.adjoin F G) = X.adjoin F G)
    (hV : S.run V.port (S.screen.adjoin G H) = S.screen.adjoin G H)
    (eqn : (first U D).trans ((Gate.refl A).prod V) =
      (((Gate.refl A).prod V).trans (middle W B)).trans (first U D)) :
    X.run W.port (X.adjoin F H) = X.adjoin F H := by
  let Z := X.adjoin F (S.screen.adjoin G H)
  have hi : X.run (first U D).port Z = Z := by
    dsimp only [Z]
    rw [first, Port.port_trans, Rack.run_trans, Port.port_trans, Rack.run_trans,
      ← X.assoc_adjoin, Rack.run_port_symm, port_prod, X.run_prod_adjoin,
      hU, Port.port_refl, Rack.run_refl]
  have hj : X.run ((Gate.refl A).prod V).port Z = Z := by
    dsimp only [Z]
    rw [port_prod, X.run_prod_adjoin, Port.port_refl, Rack.run_refl, hV]

  have hm := congrArg (fun g => X.run g.port Z) eqn
  simp only [Port.port_trans, Rack.run_trans, hi, hj] at hm
  have hk : X.run (middle W B).port Z = Z :=
    X.run_injective _ (hm.symm.trans hi.symm)
  have hh := congrArg (X.run (skip A B D).port) hk
  dsimp only [Z] at hh
  rw [middle, Port.port_trans, Rack.run_trans, Rack.run_symm_port,
    Port.port_trans, Rack.run_trans, run_skip, port_prod, X.run_prod_adjoin,
    Port.port_refl, Rack.run_refl] at hh
  exact dist_eq_zero.mp (by rw [← X.dist_adjoin_left _ _ G, hh, dist_self])

private theorem unit_put (p : Port finiteKit.unit A) (a : A) (u : finiteKit.unit) :
    p.put a u = a :=
  p.put_get a

private theorem unit_ext (p q : Port finiteKit.unit A) : p = q :=
  Port.ext (fun a u => by rw [unit_put, unit_put])

private theorem bare_add (p : Port finiteKit.unit A) (r : X.Flag finiteKit.unit)
    (D E : S.Flag A) :
    X.run p r + X.play (D + E) = (X.run p r + X.play D) + X.play E := by
  have hp : p.Apart (.refl A) := by intro a u b; rw [unit_put, unit_put]
  have hp' (D : S.Flag A) :
      X.run hp.pair (X.adjoin r D) = X.run p r + X.play D := by
    rw [X.run_adjoin, Rack.run_refl]
  rw [← hp', X.adjoin_add_right, Rack.run_add, hp', ← Rack.run_trans,
    hp.right_pair, Rack.run_refl]

end

section

variable {S : Static} {C : Climate S} (hc : C.Valid)
include hc

/-- Thermal addition associates with any pair of tags. -/
theorem thermal_tags {A B D : Alphabet} (p : Port A D) (q : Port B D) (t s u : ℝ) :
    C.thermal D t + (C.tag p s + C.tag q u) =
      C.tag p s + (C.thermal D t + C.tag q u) := by
  have := hc.cone
  rw [add_comm (C.thermal D t), add_comm (C.thermal D t), hc.tag_eq, hc.tag_eq,
    ← hc.embed_coneAdd, ← hc.embed_warm, ← hc.embed_warm, ← hc.embed_coneAdd]
  exact congrArg _ (by rw [← zero_add t, ← EN.coneAdd_warm, EN.warm_zero, zero_add])

theorem split_cold {A B D : Alphabet}
    (p : Port A D) (q : Port B D) (a : p.Apart q)
    (g : Gate (A.prod B) D) (hp : a.pair = g.port) (t : ℝ) :
    C.tag p (-t) = C.thermal D (-t) + C.tag q t := by
  rw [hc.tag_cancel_joint a, hp, neg_neg, Climate.tag, hc.run_thermal_gate]

end

namespace Recipe

variable {G I : Type} [Finite I] (R : Recipe G I)

theorem lock_word (g : G) : (R.lock g).Apart (R.word g) :=
  (Port.apart _ _).post _

private theorem word_lock_joint (g : G) :
    (R.lock_word g).symm.pair =
      ((Gate.swap _ _).trans (R.openBox g).symm).port := by
  apply Port.ext
  intro a t
  rw [Port.Apart.put_pair]
  simp [word, lock]

variable {S : Static} {C : Climate S} (hc : C.Valid)
include hc

theorem word_cold (g : G) (t : ℝ) :
    C.tag (R.word g) (-t) = C.thermal _ (-t) + C.tag (R.lock g) t :=
  split_cold hc _ _ _ _ (R.word_lock_joint g) t

private theorem latch_tag {A : Alphabet} (p : Port A R.stock.core) (ht : 0 ≤ R.theta) :
    (R.palette C).Latched S.screen (C.thermal _ (-R.theta) + C.tag p R.theta) 1 := by
  have eqtherm (B : Alphabet) (t : ℝ) :
      S.screen.adjoin (C.thermal B t) (C.thermal B t) = C.thermal _ t :=
    (hc.thermal_prod _ _ _).symm
  unfold Palette.Latched
  change S.run R.latch.port (S.screen.adjoin _ ((C.thermal _ (-R.theta)).scale 1)) = _
  simp only [← Score2.dilate_eq, one_dilate]
  rw [S.screen.adjoin_add_left, eqtherm]
  change S.run _ (C.thermal _ _ + S.run _ (C.tag p _)) = C.thermal _ _ + S.run _ (C.tag p _)
  rw [Rack.run_add, hc.run_thermal_gate, ← C.tag_trans, ← C.tag_trans]
  exact congrArg _ (hc.tag_eq_hot ht (fun _ _ => Iff.rfl))

theorem palette_latch_x (ht : 0 ≤ R.theta) (g : G) :
    (R.palette C).Latched S.screen ((R.palette C).x g) 1 := by
  change (R.palette C).Latched S.screen (C.tag (R.word g) (-R.theta)) 1
  rw [R.word_cold hc]
  exact R.latch_tag hc _ ht

theorem palette_latch_zero (ht : 0 ≤ R.theta) :
    (R.palette C).Latched S.screen 0 1 := by
  have h := R.latch_tag hc (.refl _) ht
  rwa [C.tag_refl, ← hc.thermal_add, neg_add_cancel, hc.thermal_zero] at h

theorem pin_lock (g : G) {t : ℝ} (ht : 0 ≤ t) :
    C.tag R.pin t = S.run (R.lock g) (C.tag (.right _ _) t) := by
  rw [← C.tag_trans]
  exact hc.tag_eq_hot ht (fun _ _ => Iff.rfl)

theorem keep_lock (g : G) {t : ℝ} (ht : 0 ≤ t) :
    C.tag (R.rod g) t + C.tag R.pin t = C.tag (R.lock g) t := by
  rw [rod, C.tag_trans, R.pin_lock hc g ht, ← Rack.run_add, ← hc.thermal_prod]
  rfl

theorem palette_x_eq (ht : 0 ≤ R.theta) (g : G) :
    (R.palette C).x g = (R.palette C).k g + ((R.palette C).cold + (R.palette C).k') := by
  have h := R.word_cold hc g R.theta
  rw [← R.keep_lock hc g ht, thermal_tags hc] at h
  exact h

omit hc in
theorem nuisance_lock (i : I) (g h : G) (a : R.stock.core) :
    R.nuisance i g h a =
      let l := (R.lock g).get a
      R.mix i (R.M h ((R.M g).symm (l.1 - l.2))) := by
  have eqn :
      ((R.lock g).get a).1 - ((R.lock g).get a).2 = R.M g a.1 - R.b a.2.2 :=
    add_sub_add_left_eq_sub ..
  dsimp only [nuisance]
  rw [eqn, map_sub (R.M g).symm, AddEquiv.symm_apply_apply]

omit hc in
theorem hook_symm (i : I) (g h : G) (q : R.stock.full) :
    (R.hook i g h).symm q = (q.1, R.addPhase i (R.nuisance i g h q.1) q.2) := rfl

omit hc in
private theorem addPhase_inj (i : I) (v : R.Phase i) :
    Function.Injective (R.addPhase i v) :=
  Function.LeftInverse.injective (g := R.addPhase i (-v))
    (fun _ => by rw [addPhase_addPhase, add_neg_cancel, addPhase_zero])

attribute [local implicit_reducible] Stock.full

private theorem hook_lock (i : I) (g h : G) {t : ℝ} (ht : 0 ≤ t) :
    let F := S.screen.adjoin (C.tag (R.lock g) t) (C.thermal R.stock.Fresh t)
    S.run (R.hook i g h).port F = F := by
  change S.run _ (S.run _ _ + C.tag _ t) = S.run _ _ + C.tag _ t
  rw [← C.tag_trans, ← hc.tag_joint ((Port.apart _ _).pre_left (R.lock g)),
    ← C.tag_trans]
  apply hc.tag_eq_hot ht
  intro x y
  simp only [Port.get_trans, Port.get_port, hook_symm, Port.Apart.get_pair,
    Port.get_left, Port.get_right, nuisance_lock]
  rw [Prod.mk.injEq, Prod.mk.injEq]
  refine and_congr_right (fun hxy => ?_)
  rw [hxy, (R.addPhase_inj _ _).eq_iff]

private theorem hook_lock_bare (i : I) (g h : G) {t : ℝ} (ht : 0 ≤ t)
    (X : Screen S) (r : X.Flag finiteKit.unit) (p : Port finiteKit.unit R.stock.core) :
    let K := (X.play (C.tag (R.rod g) t) + X.run p r) + X.play (C.tag R.pin t)
    let F := X.adjoin K (C.thermal R.stock.Fresh t)
    X.run (R.hook i g h).port F = F := by
  dsimp only
  rw [add_comm _ (X.run p r), ← bare_add, R.keep_lock hc _ ht, add_comm (X.run p r),
    X.adjoin_add_left, ← X.play_adjoin, Rack.run_add, ← X.play_run,
    R.hook_lock hc i g h ht, ← Rack.run_trans, ← Rack.run_trans, ← Rack.run_trans]
  congr 2
  exact unit_ext ..

omit hc in
private noncomputable def probe (i : I) (g h : G) (a : R.stock.core) : R.Phase i :=
  R.mix i (R.M h (a.1 - (R.M g).symm a.2.1))

omit hc in
private theorem commutes (i : I) (g h : G) :
    let U := first R.latch R.stock.Fresh
    let V := (Gate.refl R.stock.core).prod (R.shift i _ (R.probe i g h)).symm
    let W := middle (R.hook i g h) R.stock.core
    U.trans V = (V.trans W).trans U := by
  have eqn (a b : R.stock.core) :
      R.probe i g h (R.latch (a, b)).2 =
        R.probe i g h b + R.nuisance i g h a := by
    simp only [probe, latch_apply, nuisance, map_add]
    rw [add_sub_add_comm, map_add, map_add]
  dsimp only
  apply Gate.ext
  rintro ⟨a, b, c⟩
  change (a, (R.latch (a, b)).2, R.addPhase i (-(R.probe i g h (R.latch (a, b)).2)) c) =
    (a, (R.latch (a, b)).2, R.addPhase i (-R.nuisance i g h a) (R.addPhase i (-(R.probe i g h b)) c))
  rw [eqn, addPhase_addPhase, neg_add]

private theorem hook_cold (i : I) (g h : G) (t : ℝ)
    (X : Screen S) (F : X.Flag R.stock.core)
    (hF : X.run R.latch.port (X.adjoin F (C.thermal _ t)) = X.adjoin F (C.thermal _ t)) :
    X.run (R.hook i g h).port (X.adjoin F (C.thermal R.stock.Fresh t)) =
      X.adjoin F (C.thermal _ t) := by
  refine commutator X F _ _ _ _ _ hF ?_ (R.commutes i g h)
  have he : S.screen.adjoin (C.thermal R.stock.core t) (C.thermal R.stock.Fresh t) =
      C.thermal _ t := (hc.thermal_prod _ _ _).symm
  rw [he]
  exact hc.run_thermal_gate ..

private theorem hook_join (i : I) (g h : G) {t : ℝ} (ht : 0 ≤ t)
    (X : Screen S) (F : X.Flag R.stock.core)
    (hF : X.run R.latch.port (X.adjoin F (C.thermal _ (-t))) =
      X.adjoin F (C.thermal _ (-t)))
    (r : X.Flag finiteKit.unit) (p : Port finiteKit.unit R.stock.core) :
    let K := (X.play (C.tag (R.rod g) t) + X.run p r) + X.play (C.tag R.pin t)
    let H := X.run (.left _ R.stock.Fresh) (F + K)
    X.run (R.hook i g h).port H = H := by
  dsimp only
  rw [← X.adjoin_zero, ← hc.thermal_zero, ← neg_add_cancel t, hc.thermal_add,
    X.adjoin_add, Rack.run_add, R.hook_cold hc _ _ _ _ _ _ hF, R.hook_lock_bare hc _ _ _ ht]

private theorem scale_clamped {A B : Alphabet} (p : Port A B) (t s : ℝ) :
    (C.tag p t).scale s = C.tag p (max s 0 * t) := by
  rw [← hc.scale_tag p t (le_max_right _ _),
    ← Score2.dilate_eq, ← Score2.dilate_eq, dilate_clamp]

theorem palette_compatible (ht : 0 ≤ R.theta) : (R.palette C).Compatible := by
  intro X F s hF r p i g h
  have hg : ((R.palette C).k g).scale s = C.tag (R.rod g) (max s 0 * R.theta) :=
    scale_clamped hc ..
  have hp : (R.palette C).k'.scale s = C.tag R.pin (max s 0 * R.theta) :=
    scale_clamped hc ..
  rw [hg, hp]
  have hz : (R.palette C).cold.scale s = C.thermal _ (-(max s 0 * R.theta)) := by
    change (C.thermal _ _).scale _ = _
    rw [← C.tag_refl, scale_clamped hc, mul_neg, C.tag_refl]
  rw [Palette.Latched, hz] at hF
  exact R.hook_join hc i g h (mul_nonneg (le_max_right ..) ht) X F hF r p

end Recipe
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
