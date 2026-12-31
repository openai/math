module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-!
# Reading on an axis; tape-first sections

Helpers for surface peeling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac
open ArithmeticIntersections WireSys

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)
    {I J : Type} [Finite I] [Finite J] {C : B.R.N}

open Classical in
/-- Read a predicate on an axis. Dummy `⊥` if not supported there. -/
def fromAxis (x : J) (p : (T.prod J).pred C) : T.unary.pred C :=
  if h : ∃ q, T.axis x q = p then h.choose else ⊥

theorem axis_fromAxis {x : J} {p : (T.prod J).pred C}
    (hp : (T.axis x).range.mem p) : T.axis x (T.fromAxis x p) = p := by
  rw [Emb.mem_range] at hp
  simpa only [fromAxis, dite_eq_left hp] using hp.choose_spec

@[simp] theorem fromAxis_axis (x : J) (q : T.unary.pred C) :
    T.fromAxis x (T.axis x q) = q :=
  (T.axis x).injective (T.axis_fromAxis ((T.axis x).app_mem_range q))

section

variable [T.ProductLaws]

theorem mem_axis_range (x : J) (p : (T.prod J).pred C) :
    (T.axis x).range.mem p ↔ ∀ y, y ≠ x → (T.const y).mem p := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨q,rfl⟩ y hy
    exact T.axis_const hy q
  let f : Unit ↪ J := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim ..⟩
  obtain ⟨q,rfl⟩ := (T.reindex_iff f p).mpr (fun y hy => h y (fun he => hy ⟨(), he.symm⟩))
  obtain ⟨r,rfl⟩ := T.axis_surjective () q
  exact ⟨r, (T.reindex_axis f () r).symm⟩

theorem axis_range_bool {x y : Bool} (h : x ≠ y) : (T.axis x).range = T.const y := by
  ext C p
  rw [mem_axis_range]
  refine ⟨fun hp => hp y h.symm, fun hp z hz => ?_⟩
  have : z = y := by cases x <;> cases y <;> cases z <;> simp_all
  exact this.symm ▸ hp

theorem axis_fromAxis_bool {x y : Bool} (h : x ≠ y) {p : (T.prod Bool).pred C}
    (hp : (T.const y).mem p) : T.axis x (T.fromAxis x p) = p :=
  T.axis_fromAxis (by rwa [T.axis_range_bool h])

end

namespace Atlas

variable {T} (A : T.Atlas) [A.Valid] {w : ℝ}

/-- Sections, tape factor first. -/
def Γ (y : J) (hw : 0 ≤ w) (p : (T.prod J).pred C) :
    (T.prod J).pred (A.wire hw ⊗ₒ C) :=
  (T.prod J).map (tBraid _ _).hom (A.sections y hw p)

variable [T.ProductLaws]

theorem Γ_const (y : J) (hw : 0 ≤ w) (p : (T.prod J).pred C) :
    (T.const y).mem (A.Γ y hw p) :=
  (T.const y).map _ (A.sections_const y hw p)

theorem axis_fromAxis_Γ {x y : Bool} (h : x ≠ y) (hw : 0 ≤ w)
    (p : (T.prod Bool).pred C) :
    T.axis x (T.fromAxis x (A.Γ y hw p)) = A.Γ y hw p :=
  T.axis_fromAxis_bool h (A.Γ_const y hw p)

theorem Γ_reindex (f : I ↪ J) (y : I) (hw : 0 ≤ w) (p : (T.prod I).pred C) :
    A.Γ (f y) hw (T.reindex f p) = T.reindex f (A.Γ y hw p) := by
  unfold Γ
  rw [sections_reindex, RawPP.Hom.app_map]

theorem Γ_act {y : J} {z : J → T.Z} (hz : z y = 1)
    (hw : 0 ≤ w) (p : (T.prod J).pred C) :
    A.Γ y hw (T.act z p) = T.act z (A.Γ y hw p) := by
  unfold Γ
  rw [sections_act A hz, RawPP.Hom.app_map]

theorem Γ_actAt {x y : J} (h : x ≠ y) (z : T.Z)
    (hw : 0 ≤ w) (p : (T.prod J).pred C) :
    A.Γ y hw (T.actAt x z p) = T.actAt x z (A.Γ y hw p) :=
  A.Γ_act (T.here_ne h.symm z) hw p

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
