module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Model
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Integral
public import OAI.NumberTheory.Langlands.LocalFieldIntegers

/-!
# Change of finite model: algebraic preliminaries

The coefficient ring for changes of uniformizer is the ring of
integers of the maximal unramified extension (`base`). Models are
ordered by the existence of such a change. `LocalInput` packages
the basic local field facts needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Polynomial Filter

variable {p : ℕ} [Fact p.Prime]

/-- Embedded algebraic numbers over `ℚ_[p]`. -/
def alg (p : ℕ) [Fact p.Prime] : Subfield (Cp p) :=
  (algebraMap (QpBar p) (Cp p)).fieldRange

/-- Embedded algebraic integers (over `ℤ_[p]`). -/
def int (p : ℕ) [Fact p.Prime] : Subring (Cp p) :=
  (integers (Cp p)).toSubring ⊓ (alg p).toSubring

/-- The unramified algebraic integers. -/
def base (p : ℕ) [Fact p.Prime] : Subring (Cp p) :=
  int p ⊓ FixedPoints.subring (Cp p) (inertia p)

lemma mem_int {x : Cp p} : x ∈ int p ↔ ‖x‖ ≤ 1 ∧ x ∈ alg p :=
  Iff.rfl

lemma mem_base {x : Cp p} :
    x ∈ base p ↔ x ∈ int p ∧ ∀ g ∈ inertia p, g • x = x :=
  ⟨fun h => ⟨h.1, fun g hg => h.2 ⟨g, hg⟩⟩,
    fun h => ⟨h.1, fun g => h.2 g g.property⟩⟩

lemma base_bounded : IntCoeffs (base p) :=
  fun a => a.property.1.1

lemma base_fixed (a : base p) {g : Gp p} (hg : g ∈ inertia p) : g • (a : Cp p) = a :=
  (mem_base.mp a.property).2 g hg

lemma base_dvd (a b : base p) (h : ‖(b : Cp p)‖ ≤ ‖(a : Cp p)‖)
    (ha : 0 < ‖(a : Cp p)‖) : a ∣ b := by
  let q := (b : Cp p) / (a : Cp p)
  have hq : q ∈ base p := by
    refine mem_base.mpr ⟨mem_int.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [show q = _ / _ from rfl, norm_div]
      exact (div_le_one ha).mpr h
    · exact (alg p).div_mem b.property.1.2 a.property.1.2
    · intro g hg
      unfold q
      have e : g • q = g • (b : Cp p) / g • (a : Cp p) :=
        map_div₀ (MulSemiringAction.toRingHom (Gp p) (Cp p) g) _ _
      exact e.trans (by rw [base_fixed _ hg, base_fixed _ hg])
  exact ⟨⟨q, hq⟩, Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.mp ha)).symm⟩

lemma smul_ev {g : Gp p} (hg : g ∈ inertia p) (P : (base p)[X]) (x : Cp p) :
    g • ev x P = ev (g • x) P := by
  suffices h : (MulSemiringAction.toRingHom (Gp p) (Cp p) g).comp (ev (R := base p) x) =
      ev (g • x) by exact DFunLike.congr_fun h P
  ext a
  · simp only [RingHom.comp_apply, ev_C]
    exact base_fixed _ hg
  · rw [RingHom.comp_apply, ev_X, ev_X]
    rfl

lemma Model.pi_int (m : Model p) : m.pi ∈ int p :=
  ⟨m.norm_lt.le, m.alg⟩

lemma Model.roots_int (m : Model p) (a : Cp p) (ha : a ∈ m.roots) : a ∈ int p := by
  refine mem_int.mpr ⟨(m.norm_roots a ha).trans_le m.norm_lt.le, ?_⟩
  obtain ⟨g, _, rfl⟩ := (m.mem _).mp ha
  obtain ⟨x, hx⟩ := m.alg
  rw [← hx, Cp.smul_algebraMap]
  exact ⟨_, rfl⟩

namespace Model

/-- Representability of an integer in the model. -/
def Covers (m : Model p) (x : Cp p) : Prop :=
  ∃ P : (base p)[X], ev m.pi P = x

lemma covers_trans {m n : Model p} {x : Cp p}
    (h : m.Covers x) (h' : n.Covers m.pi) : n.Covers x := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := h'
  exact ⟨P.comp Q, by rw [ev_comp, hQ, hP]⟩

instance : Preorder (Model p) where
  le m n := n.Covers m.pi
  le_refl m := ⟨X, ev_X _⟩
  le_trans _ _ _ := covers_trans

lemma Covers.mono {m n : Model p} {x : Cp p}
    (h : m.Covers x) (h' : m ≤ n) : n.Covers x :=
  covers_trans h h'

end Model

/-- Local field inputs for arithmetic tubes. -/
class LocalInput (p : ℕ) [Fact p.Prime] : Prop where
  /-- Unramified coefficients. -/
  discrete (a : base p) : ‖(a : Cp p)‖ < 1 → ‖(a : Cp p)‖ ≤ (p : ℝ)⁻¹
  /-- Every two algebraic integers are covered by a common model. -/
  pair {x y : Cp p} (hx : x ∈ int p) (hy : y ∈ int p) :
    ∃ m : Model p, m.Covers x ∧ m.Covers y

variable [LocalInput p]

instance : Nonempty (Model p) := by
  obtain ⟨m, _⟩ := LocalInput.pair (int p).zero_mem (int p).zero_mem
  exact ⟨m⟩

instance : IsDirectedOrder (Model p) :=
  ⟨fun m n => LocalInput.pair m.pi_int n.pi_int⟩

lemma eventually_covers {x : Cp p} (hx : x ∈ int p) :
    ∀ᶠ m : Model p in atTop, m.Covers x := by
  obtain ⟨m, hm, _⟩ := LocalInput.pair hx hx
  exact (eventually_ge_atTop m).mono fun _ => hm.mono

omit [LocalInput p] in
lemma exists_int_approx {x : Cp p} (hx : ‖x‖ ≤ 1) (h : ℕ) :
    ∃ y ∈ int p, dist x y ≤ radius p h := by
  obtain ⟨z, hz⟩ := (Cp.denseRange p).exists_dist_lt x (radius_pos p h)
  refine ⟨_, mem_int.mpr ⟨?_, ⟨z, rfl⟩⟩, hz.le⟩
  rw [← dist_zero_right]
  refine (dist_triangle_max _ x _).trans ?_
  rw [dist_comm _ x, dist_zero_right]
  exact max_le (hz.le.trans (radius_le_one ..)) hx

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
