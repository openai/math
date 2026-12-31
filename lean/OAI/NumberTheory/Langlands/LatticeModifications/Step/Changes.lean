module

public import OAI.NumberTheory.Langlands.LatticeModifications.MerEdge

/-!
# Changes of meromorphic step frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {s : Step n E} {t : Tag p K}
  {X Y : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}
  {f f' f'' : Gauge n E (MF p K)} {g g' : s.Edge t.mer} {b c : ℝ}

lemma Edge.mer_across (g : s.Edge t.mer) :
    Gauge.map MF.ofWB (Edge.src g) * s.diag t.merZ =
      s.diag t.merZ * Gauge.map MF.ofWB (Edge.dst g) :=
  (across_iff_diag_map MF.ofWB_injective (show MF.ofWB t.mer = t.merZ.val from rfl)).mp
    (Edge.across _)

/-- Change of meromorphic step basis on right: `f' = f * g.src`. -/
def Changes (g : s.Edge t.mer) (f f' : Gauge n E M) :=
  f * Gauge.map MF.ofWB (Edge.src g) = f'

namespace Changes

lemma eqn (h : Changes g f f') :
    f * Gauge.map MF.ofWB (Edge.src g) = f' := h

lemma dst (h : Changes g f f') :
    f * s.diag t.merZ * Gauge.map MF.ofWB (Edge.dst g) = f' * s.diag t.merZ := by
  rw [mul_assoc, ← Edge.mer_across, ← mul_assoc, h.eqn]

lemma refl (s : Step n E) (t : Tag p K) (f : Gauge n E M) :
    Changes (1 : s.Edge t.mer) f f := by simp [Changes]

lemma trans (h : Changes g f f') (h' : Changes g' f' f'') :
    Changes (g*g') f f'' := by rw [Changes, map_mul, map_mul, ← mul_assoc, h.eqn, h'.eqn]

lemma symm (h : Changes g f f') : Changes g⁻¹ f' f := by
  simp [Changes, ← h.eqn]

lemma unique (h : Changes g f f') (h' : Changes g' f f') : g = g' := by
  apply Edge.ext
  · exact Gauge.map_injective MF.ofWB_injective
      (mul_left_cancel <| h.eqn.trans h'.eqn.symm)
  · exact Gauge.map_injective MF.ofWB_injective
      (mul_left_cancel <| h.dst.trans h'.dst.symm)

lemma renders (h : Changes g f f') (hf : s.Renders t f X Y) :
    s.Renders t f' X Y :=
  ⟨(Coset.mk_eq_mk.mpr ⟨_,h.eqn⟩).symm.trans hf.src,
    (Coset.mk_eq_mk.mpr ⟨_,h.dst⟩).symm.trans hf.dst⟩

lemma adapts (h : Changes g f f') (hf : f.Pole 0) :
    s.Adapts t f' g := by rwa [Adapts, ← h.eqn, mul_inv_cancel_right]

end Changes

lemma exists_changes (h : Coset.mk B f = Coset.mk B f')
    (h' : Coset.mk B (f * s.diag t.merZ) = Coset.mk B (f' * s.diag t.merZ)) :
    ∃ g : s.Edge t.mer, Changes g f f' := by
  obtain ⟨u,hu⟩ := Coset.mk_eq_mk.mp h
  obtain ⟨v,hv⟩ := Coset.mk_eq_mk.mp h'
  refine ⟨Edge.mk u v ?_,hu⟩
  rw [across_iff_diag_map MF.ofWB_injective
    (show MF.ofWB t.mer = t.merZ.val from rfl)]

  apply mul_left_cancel (a := f)
  rw [← mul_assoc, ← mul_assoc]
  change f * Gauge.map MF.ofWB u = _ at hu
  rw [hu]; exact hv.symm

lemma Renders.changes (h : s.Renders t f X Y) (h' : s.Renders t f' X Y) :
    ∃ g : s.Edge t.mer, Changes g f f' :=
  exists_changes (h.src.trans h'.src.symm) (h.dst.trans h'.dst.symm)

lemma renders_of (s : Step n E) (t : Tag p K) (x : Gauge n E R) :
    s.Renders t (Gauge.map MF.of x) (Coset.mk A x) (Coset.mk A (x * s.diag t.z)) := by
  refine ⟨rfl,?_⟩
  rw [Coset.toMer_mk, map_mul, map_diag, t.of_z]

lemma Renders.adapts (h : s.Renders t f X Y) (he : s.Modifies t.z X Y) :
    ∃ g, s.Adapts t f g := by
  obtain ⟨x,rfl,rfl⟩ := he
  obtain ⟨g,hg⟩ := (renders_of ..).changes h
  exact ⟨_,hg.adapts (Gauge.pole_mf_of _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Step
