module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.NSys
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Relations
public import OAI.NumberTheory.Transcendence.Groups.RSys.Readable

/-!
# Nori systems and their underlying gauge representations

`NSys` with `IsNoriSys` have underlying `GSys` with `IsNori`. Conversely,
any such gauge system has a comparison matrix making it a Nori system.
Groups, subobjects, morphisms, subquotient and generation are already
determined by gauge actions, since the period jumps themselves come
from gauges.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Groups

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

variable {K : Type} [Field K] {s : K →+* ℂ} {U V : GSys s n}

lemma GSys.isomorphic_of_T_eq (h : U.T = V.T) : U.Isomorphic V := by
  refine ⟨1, isHom_iff.mpr ⟨U.isHom_id.rat, ?_⟩, ?_⟩
  · simp [h]
  · simp [Function.Bijective, Function.Injective, Function.Surjective]

lemma IsNori.of_T_eq (hu : IsNori s U) (h : U.T = V.T) : IsNori s V :=
  (tensorClosed_isNori s).iso hu (GSys.isomorphic_of_T_eq h)

namespace MixedTate

variable {X : NSys n} {Y : NSys m}

namespace NSys

lemma betti_T : X.betti.T = X.T := rfl
lemma betti_P : X.betti.P = 1 := rfl

variable (X Y)

lemma betti_sum : betti (X.sum Y) = X.betti.sum Y.betti :=
  RSys.ext (map_one glSum).symm rfl


lemma betti_tens : betti (X.tens Y) = X.betti.tens Y.betti :=
  RSys.ext (map_one glTens).symm rfl

lemma betti_dual : betti X.dual = X.betti.dual :=
  RSys.ext (map_one glDual).symm rfl

lemma betti_unit :
    betti (RSys.unit qbar (Gauge qbarMap)) = RSys.unit ⊤ (Gauge qbarMap) :=
  rfl

end NSys

namespace IsNoriSys

lemma isNori_betti (hx : IsNoriSys X) : IsNori qbarMap X.betti := by
  suffices h : IsNori qbarMap (X.restrict ⊤ id) from h.of_T_eq rfl
  apply hx.restrict le_top id
  rintro _ _ _ _ ⟨_,_,r,rfl⟩
  exact (Cell.isNori_gsys qbarMap r.b).of_T_eq rfl

lemma T_mul (hx : IsNoriSys X) (g h : Gauge qbarMap) :
    X.T (g*h) = X.T g * X.T h := hx.isNori_betti.T_mul g h

lemma T_one (hx : IsNoriSys X) : X.T 1 = 1 := hx.isNori_betti.T_one

lemma T_inv (hx : IsNoriSys X) (g : Gauge qbarMap) :
    X.T g⁻¹ = (X.T g)⁻¹ := hx.isNori_betti.T_inv g

end IsNoriSys


variable [NGaugeJumps]

/-- Reading all generators of Nori systems by gauges. -/
def nReader : RSys.Gen qbar (Gauge qbarMap) → Gauge qbarMap :=
  Sum.elim id (fun σ => (NGaugeJumps.exists_gauge _ σ.prop).choose)

namespace IsNoriSys

lemma T_reader (hx : IsNoriSys X) (i : RSys.Gen qbar (Gauge qbarMap)) :
    X.T (nReader i) = X.gen i := by
  cases i with
  | inl => rfl
  | inr σ =>
    refine hx.gen_eq (i := .inl _) ?_
    rintro _ _ _ _ ⟨_,_,r,rfl⟩
    exact (NGaugeJumps.exists_gauge _ σ.prop).choose_spec r

lemma jump_mem_range (hx : IsNoriSys X) (σ : GalC) (hσ : Fixes σ qbar) :
    X.jump σ ∈ Set.range X.T :=
  ⟨_,hx.T_reader (.inr ⟨_,hσ⟩)⟩

lemma reads_betti (hx : IsNoriSys X) : RSys.Reads nReader X.betti X :=
  ⟨hx.T_reader⟩

lemma group_eq_betti (hx : IsNoriSys X) : X.group = X.betti.group :=
  le_antisymm hx.reads_betti.group_le (X.betti.group_top_le X.zClosed_group
    X.definedOver_group X.T_mem_group)


lemma isSub_betti (hx : IsNoriSys X) {S} :
    X.IsSub S ↔ X.betti.IsSub S := RSys.isSub_congr hx.group_eq_betti

lemma isSub_iff (hx : IsNoriSys X) {S} :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧ ∀ g, MatStable (X.T g).val S :=
  hx.isSub_betti.trans GSys.isSub_iff

variable (hx : IsNoriSys X) (hy : IsNoriSys Y)
include hx hy

lemma joint_eq_betti : X.joint Y = X.betti.joint Y.betti := by
  have h := group_eq_betti (.sum hx hy)
  rw [NSys.betti_sum] at h
  exact le_antisymm (RSys.joint_le_iff_sum.mpr h.le) (RSys.joint_le_iff_sum.mpr h.ge)

lemma isHom_betti {f} : X.IsHom Y f ↔ X.betti.IsHom Y.betti f := by
  simp only [RSys.isHom_iff_joint, hx.joint_eq_betti hy]

lemma isHom_iff {f} :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧ ∀ g, f * (X.T g).val = (Y.T g).val * f :=
  (hx.isHom_betti hy).trans GSys.isHom_iff

lemma subquotient_betti : X.Subquotient Y ↔ X.betti.Subquotient Y.betti :=
  ⟨fun h => h.of_joint_le (hx.joint_eq_betti hy).ge, fun h => h.of_joint_le (hx.joint_eq_betti hy).le⟩

lemma generatedBy_betti : X.GeneratedBy Y ↔ X.betti.GeneratedBy Y.betti :=
  ⟨fun h => h.of_joint_le (hx.joint_eq_betti hy).ge, fun h => h.of_joint_le (hx.joint_eq_betti hy).le⟩

end IsNoriSys


lemma isNori_qbar_iff [Cell.Frames.Existence] {U : GSys qbarMap n} :
    IsNori qbarMap U ↔ ∃ X : NSys n, IsNoriSys X ∧ U.T = X.T := by
  refine ⟨fun hu => ?_, ?_⟩
  · have h : IsNori qbarMap ≤ IsNoriSys.Reading nReader := by
      refine RSys.Pred.generate_le ?_ (tensorClosed_isNoriSys.reading _ _)
      rintro _ _ _ _ ⟨_,_,b,rfl⟩
      have hn := (Cell.Frames.ofB b).isNoriSys_nsys
      exact ⟨_, hn.reads_betti, hn⟩
    obtain ⟨X,hr,hx⟩ := h _ _ _ _ hu
    exact ⟨X,hx,funext hr.inl⟩
  · rintro ⟨X,hx,h⟩
    exact hx.isNori_betti.of_T_eq h.symm

end MixedTate
end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.Cell.Frames

open CategoryTheory MonoidalCategory AlgebraicGeometry MixedTate Groups

variable [NGaugeJumps]
variable {X Y : Cell (SchFT qbar)} {i j k d : ℤ}
variable {n m p : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq p] [Fintype p]

lemma isHom_nsys_pull (f : X ⟶ Y) (a : Y.Frames qbarMap i m) (b : X.Frames qbarMap i n) :
    a.nsys.IsHom b.nsys (pullMat qbarMap f a.b b.b) :=
  (a.isNoriSys_nsys.isHom_betti b.isNoriSys_nsys).mpr (isHom_gsys_pull ..)


lemma isHom_nsys_shift (h : d+j=i) (a : (X.shift d).Frames qbarMap i m)
    (b : X.Frames qbarMap j n) :
    a.nsys.IsHom b.nsys (shiftMat qbarMap h a.b b.b) :=
  (a.isNoriSys_nsys.isHom_betti b.isNoriSys_nsys).mpr (isHom_gsys_shift ..)

lemma isHom_nsys_cross (h : i+j=k) (a : X.Frames qbarMap i m) (b : Y.Frames qbarMap j n)
    (c : (X ⊗ Y).Frames qbarMap k p) :
    (a.nsys.tens b.nsys).IsHom c.nsys (crossMat qbarMap h a.b b.b c.b) := by
  rw [IsNoriSys.isHom_betti (.tens a.isNoriSys_nsys b.isNoriSys_nsys) c.isNoriSys_nsys, NSys.betti_tens]
  exact isHom_gsys_cross ..

lemma isHom_nsys_iff (a : X.Frames qbarMap i m) (b : Y.Frames qbarMap j n)
    (f : X.HB (Sp.pt qbarMap) ℚ i →ₗ[ℚ] Y.HB (Sp.pt qbarMap) ℚ j) :
    a.nsys.IsHom b.nsys (LinearMap.toMatrixOver (algebraMap ℚ ℂ) a.b b.b f) ↔
      ∀ (g : Gauge qbarMap) x, f.baseChange ℂ (g.act X i x) =
        g.act Y j (f.baseChange ℂ x) :=
  (a.isNoriSys_nsys.isHom_betti b.isNoriSys_nsys).trans (isHom_gsys_iff ..)


lemma isomorphic_nsys (a : X.Frames qbarMap i m) (b : X.Frames qbarMap i n) :
    a.nsys.Isomorphic b.nsys :=
  ⟨_, (isHom_nsys_iff a b LinearMap.id).mpr (by simp), (LinearMap.bijective_toMatrixOver_mulVec ..).mpr
    Function.bijective_id⟩

lemma dual_nsys_Gm [NTateTheory] (a : (Cell.single (Gm qbar)).Frames qbarMap 1 n) :
    a.nsys.dual.Isomorphic nTate := by
  obtain ⟨r,h⟩ := NTateTheory.exists_frame
  rw [← h]
  exact (isomorphic_nsys a r).dual

end OAI.NumberTheory.Transcendence.Cell.Frames
