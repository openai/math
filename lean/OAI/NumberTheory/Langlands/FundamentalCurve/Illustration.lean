module

public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.FundamentalCurve.CommonTheorem

import OAI.NumberTheory.Langlands.ClosureHom.Factor
import OAI.NumberTheory.Langlands.FinPlace.FrobOrder
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.PlacePt.PointRational
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.FinPlace.FrobProjection

/-!
# Period and Frobenius in the finite Galois example

Accompanies the common-cover theorem (`fc:main:cover`).

Take any finite Galois number field and unramified rational prime p
(`p.Unram`: all ramification indices 1), position via `ι`, and
place w over p (so `w.arFrob` arithmetic Frobenius, see
`arFrob_mod`; `p.q` the prime). All positions allowed,
and the compact subgroup for this field means exactly those elements
acting trivially there. In the setup of `CommonAt`, take x over w as
in `relative_labels`.

At this closed point (`pin`):

* `frobenius_at_pin`:
  Forward by log p and then adjust by some k ∈ K returns us to the
  same point. For any such adjustment, forward by log p acts at the
  point as k⁻¹, and k projects to arithmetic Frobenius on the field.
  (Substitution of loci along inverse = forward action.)

  One can equivalently see this on geometric labels on this closed
  point: take ι for ℚ in `pin_stabilizer`, `tags`.
  Thus apply here with Z_ℚ identified with Z. The z preserving
  this closed point are exactly the inertia tags of that geometric
  label; i.e. motions fixing it.

* To get back via K_L, the field compact group, the time step scales by
  the order f: `CommonLocal.times` gives precisely the multiples of
  f · log p, using `q_of_frobenius`. For returns at geometric labels
  on the field quotient: `return_frobenius`.

  Thus in the Frobenius (`log p`) statement, "records" captures
  the actual Frobenius, including its orientation as above, not just its
  order.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Multiplicative

section

variable {L : Type} [Field L] [NumberField L]

theorem all_field_positions (j : L →+* AlgClosure ℚ) :
    ∃ ι : ClosureHom ℚ L, ι.emb ι.finite = j :=
  ⟨.ofEmb (algebraMap ℚ L) j (by intro x; simp), ClosureHom.ofEmb_emb ..⟩

theorem mem_KF_iff_fixed (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    (ι : ClosureHom ℚ L) (k : K) :
    k ∈ KF K ι ↔ ∀ x : L,
      GalCompact.gal K k (ι.emb ι.finite x) = ι.emb ι.finite x :=
  (mem_KF ..).trans (ι.mem_range_iff ι.finite)

end

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  (ι : ClosureHom ℚ L) (w : FinPlace L) {p : FinPlace ℚ}

theorem q_of_frobenius (hw : w.restrict (algebraMap ℚ L) = p) (hu : p.Unram L) :
    w.q = p.q ^ orderOf (w.arFrob ℚ) := by
  rw [← FinPlace.q_pow_inertiaDeg hw]
  have d (n : ℕ) :
      w.inertiaDeg ℚ ∣ n ↔ orderOf (w.arFrob ℚ) ∣ n := by
    have h := w.arFrob_zpow_mem ℚ (n : ℤ)
    rw [(FinPlace.unram_iff_inertia hw).mp hu, Subgroup.mem_bot,
      ← orderOf_dvd_iff_zpow_eq_one] at h
    exact_mod_cast h.symm
  rw [Nat.dvd_antisymm ((d _).mpr dvd_rfl) ((d _).mp dvd_rfl)]

section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [StabProjection K]

private theorem period_degree
    (P : Prolong K (.id ℚ) p) (z : P.D) (ht : z.val.1.toAdd = Real.log p.q) :
    AbsGal.degree _ (P.toGal z) = .ofAdd 1 := by
  rw [← P.toGalois_toWeil]
  apply toAdd.injective
  rw [LocalWeil.degree_toGalois]
  have e := LocalWeil.ntime_apply_na (P.toWeil z)
  rw [P.ntime_toWeil, P.time_apply, ht, p.resCard_comp] at e
  have t : (LocalWeil.degree _ (P.toWeil z)).toAdd = 1 := by
    have t := mul_right_cancel₀ (Place.finite_period_pos p).ne'
      (e.symm.trans (one_mul _).symm)
    exact_mod_cast t
  simp [t]

omit [StabProjection K] [IsGalois ℚ L] in
private theorem rational_above (hw : w.restrict (algebraMap ℚ L) = p)
    (x : PlacePt K) (hx : x.place ι = w) :
    x.rational = p := by
  rw [← x.restrict_rational ι, hx, ← hw]; rfl

private theorem gal_move (hw : w.restrict (algebraMap ℚ L) = p)
    (hu : p.Unram L) (x : PlacePt K) (hx : x.place ι = w)
    (z : TimeGroup K) (ht : z.1.toAdd = Real.log p.q)
    (hz : z • x = x) (a : L) :
    GalCompact.gal K z.2 (ι.emb ι.finite a) = ι.emb ι.finite (w.arFrob ℚ a) := by
  obtain ⟨P, rfl⟩ := Prolong.exists_pt (.id ℚ) p x (rational_above ι w hw x hx)
  let j := P.loc.bar.comp (ι.emb ι.finite)
  have hi : w.Induces P.loc.base j := {
    dense := P.denseRange_loc
    comm y := by
      simp [j]
    norm y := by
      have e := (P.abv _).symm.trans (P.pt.abv_emb ι y)
      rw [hx] at e
      exact e
  }
  let b : P.D := ⟨(ZF.rational K _).symm z, hz⟩
  obtain ⟨σ, hσ⟩ := hi.exists_intertwine (P.toGal b)
  have : σ = w.arFrob ℚ :=
    FinPlace.arFrob_unique ((FinPlace.unram_iff hw).mp hu)
      (hi.isArithFrobAt hσ (period_degree P b ht))
  have hb := ZF.galMap_gal K (.id ℚ) b
  rw [ClosureHom.id_galMap_apply, ← P.galMap_toGal] at hb
  rw [← this, ← show _ = GalCompact.gal K z.2 from hb]
  apply P.loc.bar.injective
  rw [P.loc.bar_galMap]
  exact hσ a

end

open Sites

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] [HaveStabilizers]
  [SecondCountableTopology T.K] [(Tower.Level.full : T.Level).ground.OrbitRules]
  (hw : w.restrict (algebraMap ℚ L) = p) (hu : p.Unram L)
  (h : CommonAt T) (x : PlacePt T.K) (hx : x.place ι = w)

include h in
omit [IsGalois ℚ L] in
theorem geometric_at_pin :
    ∃ X : (T.kfCurve ι).Test, Geometric X.base ∧
      T.commonLines.OnPoint x ((T.kfCover ι).up X) := by
  obtain ⟨X, hg, hp⟩ := h.inertia.all_points x
  exact ⟨(T.kfCover ι).incl.obj X, hg, hp⟩

include hw hu h hx

/-- The return at p is visible on the point itself (compact-orbit locus):
the compact adjustment records arithmetic Frobenius. -/
theorem frobenius_at_pin :
    (∃ z : TimeGroup T.K, z.1.toAdd = Real.log p.q ∧
      (T.pin x).restrict (T.coverTurn z⁻¹) = T.pin x) ∧
    ∀ z : TimeGroup T.K, z.1.toAdd = Real.log p.q →
      (T.pin x).restrict (T.coverTurn z⁻¹) = T.pin x →
      (T.pin x).restrict (T.coverTurn (z.1, 1)⁻¹) =
        (T.pin x).restrict (T.coverTurn (1, z.2⁻¹)⁻¹) ∧
      ∀ a : L, GalCompact.gal T.K z.2 (ι.emb ι.finite a) =
        ι.emb ι.finite (w.arFrob ℚ a) := by
  simp only [h.smul_pin, h.pin_injective.eq_iff]
  constructor
  · have : Real.log p.q ∈ x.rational.times := by
      rw [rational_above ι w hw x hx]; exact Place.period_mem_times p.toPlace
    obtain ⟨z, hz, ht⟩ := (x.rational_times _).mp this
    exact ⟨z, ht, hz⟩
  · intro z ht hz
    refine ⟨?_, gal_move ι w hw hu x hx z ht hz⟩
    rw [show ((z.1, 1) : TimeGroup T.K) = (1, z.2⁻¹) * z by ext <;> simp, mul_smul, hz]

/-- Returns at a geometric label on the field quotient. -/
theorem return_frobenius
    (X : (T.kfCurve ι).Test) (hX : Geometric X.base)
    (e : T.commonLines.OnPoint x ((T.kfCover ι).up X)) (t : ℝ) :
    T.commonCurve.RunningReturn (ZF.subtype T.K ι).toMonoidHom X (.ofAdd t) ↔
      t ∈ AddSubgroup.zmultiples ((orderOf (w.arFrob ℚ) : ℝ) * Real.log p.q) := by
  rw [h.toCommonCurve.returns ι X hX x e, hx, Place.finite_times,
      q_of_frobenius w hw hu, Nat.cast_pow, Real.log_pow]

end OAI.NumberTheory.Langlands.FundamentalCurve
