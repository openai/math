module

public import OAI.NumberTheory.ShaAV.Bridge.Terms
public import OAI.NumberTheory.ShaFiniteness.Op.VPlace
import OAI.NumberTheory.ShaFiniteness.Spec.Events
import OAI.NumberTheory.ShaFiniteness.Pad.Transport

/-!
# Reduction stamps and offsets

Adapted from `ShaFiniteness.Spec.{Stamps,Table}`. Choose ordinary
offsets as a function of the place rather than embedding: stamps
conjugate thanks to local-center covariance and, since both the point
(twisted) and offset (untwisted) are defined over K, can be moved
between embeddings for the same place.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness.Seed

variable {X : AV} {F : Amb} {d : X.Defined F}
variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes} {m : Mark X u}
variable {e : Pad p} {K : Amb} [NumberField K]
variable {T : Twist (X.auto d)} {P : X} {x : u.Γ}

lemma Stamp.scale (h : Stamp m e T P x) (n : ℤ) :
    Stamp m e (T.scale n) (n • P) (n • x) := by
  rw [Stamp] at h
  rw [Stamp, Twist.scale_ctr, ← smul_sub, map_zsmul, h, map_zsmul, map_zsmul]

lemma Stamp.offset (h : Stamp m e T P x) (y : u.Γ) :
    Stamp m e T (P + mark m y) (x + y) := by
  rw [Stamp] at h
  rw [Stamp, add_sub_right_comm, map_add, h, map_add, map_add]

variable (facts : Facts X) (hs : ∀ e : Pad p, X.slack (.fin e) = 1)

section
variable [MetricKit] [X.Standard] [X.Algebraic]
include facts hs

lemma Stamp.move (h : Stamp m e T P x) {e' : Pad p} (g : fixer F)
    (hi : ∀ z, ‖e' (g.val z)‖ = ‖e z‖) {y : u.Γ}
    (hy : (X.auto d).act g (mark m x) = mark m y) :
    Stamp m e' T (T.act g P) y := by
  rw [Stamp, red_eq (hs _)] at h ⊢
  rwa [← hy, ← T.cov _ _ g hi, T.sub_act, X.auto_act,
    facts.move e _ (d g.property) hi]

lemma hit (t : Term (X.auto d)) (g : fixer F) {e' : Pad p}
    (he : ∀ z, ‖e (g.val z)‖ = ‖e' z‖) {v w y : u.Γ}
    (ver : Stamp m e' t.T t.ver v) (hor : Stamp m e t.T t.hor w)
    (hy : (X.auto d).act g (mark m y) = mark m w) :
    X.chord (.fin e') (t.arg g - mark m (v - y)) 0 < 1 := by
  have hi (z) : ‖e' ((g⁻¹).val z)‖ = ‖e z‖ :=
    (he _).symm.trans (by change ‖e (g.val (g.val.symm z))‖ = _; simp)
  have h' := hor.move facts hs g⁻¹ hi (y := y) (by rw [← hy, Action.act_inv_act])
  rw [X.chord_sub_zero (hs _), ← red_eq (hs _), map_sub, map_sub,
    ← ver, ← h', ← map_sub, sub_sub_sub_cancel_right]
  rfl

private lemma place_choice (le : F ≤ K) (hd : T.Defined K P)
    (hx : ∀ t, (X.auto d).Defined K (mark m t)) (v : VPlace K p) :
    ∃ x, ∀ e : Pad p, v = VPlace.mk (padRes K e) →
      (∃ y, Stamp m e T P y) → Stamp m e T P x := by
  by_cases h : ∃ (e : Pad p), v = VPlace.mk (padRes K e) ∧ ∃ x, Stamp m e T P x
  · obtain ⟨e, rfl, x, he⟩ := h
    refine ⟨x, fun e' he' _ => ?_⟩
    obtain ⟨g, hg, hi⟩ := Pad.absTransport K e e' fun z hz => VPlace.mk_eq_mk.mp he' ⟨z,hz⟩
    let i : fixer F := ⟨g, hg.mono le⟩
    have he := he.move facts hs i hi (hx x i hg)
    rwa [hd i hg] at he
  · exact ⟨0, fun e he h' => (h ⟨e, he, h'⟩).elim⟩

end

namespace Catalog

variable (C : Catalog d S p m)

def Success (e : Pad p) (q : Fin u.d → u.Γ) : Prop :=
  ∀ i, Stamp m e (C.twist (.inl i)) (C.point (.inl i)) (q i)

def Flash (j : Job u) (ℓ : Bool) (e : Pad p) : Prop :=
  Stamp m e (C.twist (.inr j)) (C.point (.inr j)) (j.shift ℓ)

variable {C} {q : Fin u.d → u.Γ}

lemma Success.ver (h : C.Success e q) (j : Job u) (k) :
    Stamp m e (C.terms j k).T (C.terms j k).ver (C.code.ver j q k) := by
  cases k with
  | none =>
    simp only [terms, fekete, twist, Encoding.ver, Stamp, Twist.scale_ctr, scale,
      Sum.elim_inr, Job.weight, Finset.sum_smul, mul_smul,
      ← Finset.sum_sub_distrib, ← smul_sub, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul]
    exact congrArg _ (h i)
  | some k => exact ((h (C.code.row k).i).scale _).offset _

lemma Success.hor (h : C.Success e q) {j : Job u} {ℓ : Bool} (hf : C.Flash j ℓ e) (k) :
    Stamp m e (C.terms j k).T (C.terms j k).hor (C.code.hor j q ℓ k) := by
  cases k with
  | none => exact hf
  | some k => exact (h (C.code.row k).i).scale _

lemma Holds.flash (h : C.Holds K) (j : Job u) (ℓ : Bool) :
    Often K u.f (C.Flash j ℓ) :=
  (C.rates (.inr j) ℓ).mono (h _)

variable [MetricKit] [X.Standard] [X.Algebraic]
include facts hs

lemma Holds.success (h : C.Holds K) :
    ∃ q : VPlace K p → Fin u.d → u.Γ,
      Often K (1 - (u.P ^ 100)⁻¹) (fun e => C.Success e (q (VPlace.mk (padRes K e)))) := by
  choose q hq using fun (v : VPlace K p) i =>
    place_choice facts hs h.le ((C.defined (.inl i)).mono (h _)) h.fix v
  have f (i) : Often K (1 - (u.P ^ 200)⁻¹)
      (fun e : Pad p => ∃ y : u.Γ, Stamp m e (C.twist (.inl i)) (C.point (.inl i)) y) :=
    Often.mono (C.rates (.inl i)) (h _)
  refine ⟨q, (Spec.every f).imp (sub_le_sub le_rfl ?_) (fun e he i => hq _ i e rfl (he i))⟩
  rw [Fintype.card_fin]
  money only

end Catalog

end SAV.Bridge
