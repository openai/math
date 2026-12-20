module

public import OAI.NumberTheory.ShaAV.Twist.Unbounded

/-!
# Finite-level descent

We isolate two conditions:
* good behavior of multiplication and of smooth points;
* at each torsion level, all twists with cocycle valued in that torsion are
  split (at the cocycle level, not just on classes) by a single finite extension.

The former permits normalizing a twist of given period so its cocycle takes
values in the corresponding torsion. The latter then gives finiteness at every
fixed period. This is the bridge to working with unbounded periods.

Adapted from `ShaFiniteness.Descent`.
-/

@[expose] public section
noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness

variable {F K : Amb} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
variable {A : GAction F X} {B : GAction F Y} {m : ℕ}

namespace GAction

structure Regular (A : GAction F X) : Prop where
  modest : A.Modest
  div (m : ℕ) (pos : 0 < m) (x : X) : ∃ y, m • y = x
  finite (m : ℕ) (pos : 0 < m) : {x : X | m • x = 0}.Finite

def LevelFinite (A : GAction F X) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ L : Amb, NumberField L ∧
    ∀ T : Twist A, T.Killed m → T.Defined L 0

lemma Regular.of_iso (r : B.Regular) (f : X ≃+ Y)
    (hf : ∀ g x, f (A.act g x) = B.act g (f x)) : A.Regular where
  modest := Action.modest_of_injective r.modest f f.injective hf
  div m pos x := by
    obtain ⟨y, hy⟩ := r.div m pos (f x)
    exact ⟨f.symm y, f.injective (by rw [map_nsmul, f.apply_symm_apply, hy])⟩
  finite m pos := by
    refine Set.Finite.of_finite_image ?_ f.injective.injOn
    apply (r.finite m pos).subset
    rintro _ ⟨x, (hx : m • x = 0), rfl⟩
    show m • f x = 0
    rw [← map_nsmul, hx, map_zero]

lemma LevelFinite.of_rest [NumberField K] (h : F ≤ K) (s : (A.rest h).LevelFinite) :
    A.LevelFinite := by
  intro m pos
  obtain ⟨L, _, hL⟩ := s m pos
  exact ⟨K ⊔ L, inferInstance, fun T k =>
    (Action.defined_rest_iff h).mp (hL (T.rest h) (k.rest h))⟩

lemma LevelFinite.of_injective (s : B.LevelFinite) (f : X →+ Y)
    (inj : Function.Injective f) (hf : ∀ g x, f (A.act g x) = B.act g (f x)) :
    A.LevelFinite := by
  intro m pos
  obtain ⟨L, _, hL⟩ := s m pos
  refine ⟨L, inferInstance, fun T k g hg => inj ?_⟩
  have hd := hL _ (k.map B f hf)
  rw [← T.map_act B f hf, map_zero]
  exact hd g hg

lemma orbit_division {x : X} (hx : A.Defined K (m • x)) :
    A.orbit K x ⊆ (· + x) '' {t : X | m • t = 0} := by
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨A.act g x - x, ?_, sub_add_cancel _ _⟩
  show m • (A.act g x - x) = 0
  rw [smul_sub, ← A.act_nsmul, hx g hg, sub_self]

lemma Regular.smooth_nsmul_iff (r : A.Regular) (pos : 0 < m) {x : X} :
    A.Smooth (m • x) ↔ A.Smooth x := by
  refine ⟨fun hx => r.modest x ?_, fun hx => hx.nsmul m⟩
  exact ((r.finite m pos).image _).subset (orbit_division hx.alg)

end GAction

/-- Normalize the cocycle so it takes values in the torsion of the specified level. -/
lemma Twist.exists_killed (T : Twist A) (r : A.Regular)
    (pos : 0 < m) (h : T.period ∣ m) :
    ∃ U : Twist A, U.toClass = T.toClass ∧ U.Killed m := by
  obtain ⟨x, hx⟩ := T.period_dvd_iff.mp h
  have hs : A.Smooth x := by
    obtain ⟨L, _, hd⟩ := T.smooth_zero
    exact ⟨L, inferInstance, fun g hg => sub_eq_zero.mp (by
      rw [← hx, show T.coc g = 0 from hd g hg, smul_zero])⟩
  obtain ⟨y, rfl⟩ := r.div m pos x
  have hy := (r.smooth_nsmul_iff pos).mp hs
  refine ⟨T.shift y hy, T.toClass_shift y hy, fun g => ?_⟩
  rw [T.shift_coc, Pi.sub_apply, A.boundary_apply, smul_sub, hx, smul_sub, A.act_nsmul, sub_self]

lemma Twist.exists_normalized (T : Twist A) (r : A.Regular) :
    ∃ U : Twist A, U.period = T.period ∧ U.Killed U.period := by
  obtain ⟨U, e, k⟩ := T.exists_killed r T.period_pos dvd_rfl
  have he : U.period = T.period := congrArg addOrderOf e
  exact ⟨U, he, he.symm ▸ k⟩

namespace GAction

def killedSet (A : GAction F X) (m : ℕ) : Set (fixer F → X) :=
  {c | ∃ T : Twist A, T.Killed m ∧ T.coc = c}

lemma LevelFinite.finite_killed (s : A.LevelFinite) (r : A.Regular) (pos : 0 < m) :
    (A.killedSet m).Finite := by
  obtain ⟨L, _, hL⟩ := s m pos
  let tor := {x : X | m • x = 0}
  have : Finite tor := r.finite m pos
  have : Nonempty tor := ⟨⟨0, smul_zero m⟩⟩
  let res (g : fixer F) := embC L g.val
  apply (Set.finite_range (fun f : (L →ₐ[ℚ] ℂ) → tor => fun g => (f (res g)).val)).subset
  rintro _ ⟨T, k, rfl⟩
  have h : Function.FactorsThrough (fun g => (⟨_, k g⟩ : tor)) res :=
    fun _ _ e => Subtype.ext ((hL T k).act_congr (mem_fixer_iff.mp (embC_eq.mp e)))
  obtain ⟨f, hf⟩ := (Function.factorsThrough_iff _).mp h
  exact ⟨f, funext fun g => congrArg Subtype.val (congrFun hf.symm g)⟩

lemma LevelFinite.finite_level (s : A.LevelFinite) (r : A.Regular) (pos : 0 < m) :
    (Twist.toClass '' {T : Twist A | T.period ∣ m}).Finite := by
  apply ((s.finite_killed r pos).image A.mkClass).subset
  rintro _ ⟨T, h, rfl⟩
  obtain ⟨U, e, k⟩ := T.exists_killed r pos h
  exact ⟨U.coc, ⟨U, k, rfl⟩, e⟩

/-- It suffices to bound periods. -/
theorem LevelFinite.finite_classes (s : A.LevelFinite) (r : A.Regular)
    (h : ¬ A.Unbounded) : (Set.range (Twist.toClass (A := A))).Finite := by
  obtain ⟨m, pos, hm⟩ := not_unbounded_iff.mp h
  apply (s.finite_level r pos).subset
  rintro _ ⟨T, rfl⟩
  exact ⟨T, hm T, rfl⟩

end GAction
end SAV
