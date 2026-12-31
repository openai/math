module

public import OAI.NumberTheory.Langlands.WireSys.Sub
public import OAI.NumberTheory.Langlands.TensorPP.Triple

/-!
# Attainment (core)

See Paper 2 ("Attainment") (attainment lemma). Use wire spectators
here. Thus in this generality our notion could be weaker than a variant admitting
arbitrary intervals. In the arithmetic setting a stable-rectification lemma
is expected to put interval spectators into wire form after further amplification.

For convenient use and preservation we formulate completeness for attainment as
ordinary metric completeness plus the uniform descent estimate of Lemma fc:C:uniform.
The corresponding sequence-presentation characterization is a separate theorem.

Also the closure operation on subsystems, here expressed by a universal property.
A separate theorem should show every member is itself approximable in the original
subsystem (+-idempotence).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C) {X Y Z : C}

/-- Replica comparison, **unnormalized**. -/
def replicaDist (p : S.pred (X ⊗ₒ Y)) (q : S.pred (X ⊗ₒ Z)) : ℝ :=
  dist (S.ten.cyl12 Z p) (S.ten.cyl13 Y q)

/-- Completeness for attainment. -/
class Attained : Prop extends RankPP.Complete S.toRankPP where
  descend {X Y : C} (h : 0 < S.mass Y) (p : S.pred (X ⊗ₒ Y)) :
    ∃ x : S.pred X, dist (S.ten.cyl Y x) p * S.mass Y ≤ S.replicaDist p p

theorem descend [S.Attained] (h : 0 < S.mass Y) (p : S.pred (X ⊗ₒ Y)) :
    ∃ x : S.pred X, dist (S.ten.cyl Y x) p * S.mass Y ≤ S.replicaDist p p :=
  Attained.descend h p

theorem descend_eq [S.Attained] (h : 0 < S.mass Y) {p : S.pred (X ⊗ₒ Y)}
    (hp : S.ten.cyl12 Y p = S.ten.cyl13 Y p) :
    ∃ x : S.pred X, S.ten.cyl Y x = p := by
  obtain ⟨x, hx⟩ := S.descend h p
  rw [replicaDist, hp, dist_self] at hx
  refine ⟨x, dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
  exact nonpos_of_mul_nonpos_left hx h

namespace Sub

variable {S}

/-- Arbitrarily small relative approximation after spectator. -/
def Approx (U : S.Sub) (x : S.pred X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (Y : C) (p : S.pred (X ⊗ₒ Y)), 0 < S.mass Y ∧ U.mem p ∧
    dist (S.ten.cyl Y x) p < ε * S.mass Y

theorem Approx.mono {U V : S.Sub} {x : S.pred X}
    (hx : U.Approx x) (h : U ≤ V) : V.Approx x := by
  intro ε hε
  obtain ⟨Y, p, hY, hp, d⟩ := hx ε hε
  exact ⟨Y, p, hY, h hp, d⟩

theorem approx_of_cyl {U : S.Sub} {x : S.pred X}
    (h : 0 < S.mass Y) (hx : U.mem (S.ten.cyl Y x)) : U.Approx x :=
  fun _ hε => ⟨Y, _, h, hx, by rw [dist_self]; exact mul_pos hε h⟩

theorem approx_of_mem {U : S.Sub} {x : S.pred X} (hx : U.mem x) :
    U.Approx x :=
  approx_of_cyl (by rw [mass_unit]; exact zero_lt_one) (U.cyl (tUnit C) hx)

/-- Closedness under attainment in the ambient system. -/
def AttainClosed (U : S.Sub) : Prop :=
  ∀ ⦃X⦄ ⦃x : S.pred X⦄, U.Approx x → U.mem x

theorem attainClosed_sInf {s : Set S.Sub} (h : ∀ U ∈ s, U.AttainClosed) :
    (sInf s).AttainClosed :=
  fun _ _ hx U hU => h U hU (hx.mono (sInf_le hU))

/-- Close under attainment. -/
def attain (U : S.Sub) : S.Sub :=
  sInf { V : S.Sub | U ≤ V ∧ V.AttainClosed }

theorem le_attain (U : S.Sub) : U ≤ U.attain :=
  le_sInf fun _ h => h.1

theorem attainClosed_attain (U : S.Sub) : U.attain.AttainClosed :=
  attainClosed_sInf fun _ h => h.2

theorem attain_le {U V : S.Sub} (h : U ≤ V) (hv : V.AttainClosed) : U.attain ≤ V :=
  sInf_le ⟨h, hv⟩

theorem attain_mono {U V : S.Sub} (h : U ≤ V) : U.attain ≤ V.attain :=
  attain_le (h.trans V.le_attain) V.attainClosed_attain

theorem attain_eq {U : S.Sub} : U.attain = U ↔ U.AttainClosed :=
  ⟨fun h => h ▸ U.attainClosed_attain, fun h => le_antisymm (attain_le le_rfl h) U.le_attain⟩

@[simp] theorem attain_attain (U : S.Sub) : U.attain.attain = U.attain :=
  attain_eq.mpr U.attainClosed_attain

theorem Approx.mem_attain {U : S.Sub} {x : S.pred X} (hx : U.Approx x) :
    U.attain.mem x :=
  U.attainClosed_attain (hx.mono U.le_attain)

end Sub
end OAI.NumberTheory.Langlands.WireSys
