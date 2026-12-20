/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Rotor.Motion
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Archive
public import OAI.NumberTheory.RankCircuits.Torque.Probe.Denominator

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
set_option synthInstance.maxSize 4096


private lemma hawser_smul (k : NF) {S : NSA.Obj.{0}} (I : NSA.Obj.{0})
    (d : ℤˢ) (P : zMat S) :
    k.hawser I (d • P) = k.nz d • k.hawser I P := by
  standardize
  classical
  ext i j
  simp [strand_apply, icast_apply]

private lemma left_full {k : NF} {I : NSA.Obj} [f : HFinite I] {A B : k.mat I I}
    {n : ℕˢ} (p : 0 < n) (h : A * B = k.nn n • 1) : NF.Full B := by
  standardize with f p h
  let := Fintype.ofFinite I
  classical
  intro x y e
  have t := congrArg A.mulVec e
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h] at t
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at t
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr p.ne') t

namespace Rotor

lemma span_pos : 0 < span := by
  exact_mod_cast (show 0 < (span : ℝˢ) by unfold span; push_cast; trop)

variable (z : Archive)

lemma map_weight :
    z.hawser.map (weight • 1) = z.main.natMat (mahDenom span) := by
  have e : z.k.nz weight = z.k.nn (mahDenom span) := by
    standardize; simp [Pas.denom]
  change z.k.hawser (Active z.E ×ᵢ Pack z.E) (weight • (1 : zMat z.Spect)) = _
  rw [hawser_smul, z.k.hawser_one, e]
  rfl

variable {z} {m : ℕˢ} {D : Rotor z.Spect m} {t : ℝˢ}

lemma Valid.full (h : D.Valid t) (w : D.Sized) :
    z.main.Full (z.hawser.map D.encode) := by
  have p : 0 < mahDenom span := by standardize; exact Int.natAbs_pos.mpr (Pas.denom_pos _).ne'
  apply left_full (A := z.hawser.map D.decode) p
  rw [← z.hawser.map_mul, h.decode_encode w, map_weight]
  rfl

lemma Valid.ht (h : D.Valid t) :
    z.main.ht (z.hawser.map D.encode) ≤ 8*D.bill :=
  (z.hawser.ht _).trans (by
    rw [div_le_iff₀ (by trop), mul_comm _ (z.main.n : ℝˢ)]
    exact h.encode_ht)

lemma Valid.fitsSeat (h : D.Valid t) (w : D.Sized) :
    Pas.Hawser.FitsSeat z.main D.encode :=
  Pas.Hawser.fits_of_loads (by trop) (by trop) (h.encode_load w)

lemma Valid.readyEncode (h : D.Valid t) (w : D.Sized) :
    z.main.ReadyPilot (z.main.vert (z.hawser.map D.encode)) := by
  refine ⟨?_, fun σ => by rw [z.main.vert_apply]; exact h.full w⟩
  rw [z.main.priceB_vert]
  exact (z.hawser.price _).trans (h.fitsSeat w)


section

variable (z)

def pulse {m : ℕˢ} (D : Rotor z.Spect m) (s : Slot) : (z.main.X s).Aut :=
  z.main.pilot s (z.main.vert (z.hawser.map D.encode))

@[legal] theorem legal_pulse : Legal (@pulse z) := by unfold pulse; legal

variable {z} {s : Slot}

lemma Valid.pulse (h : D.Valid t) (w : D.Sized) (hs : z.main.Live s) :
    (D.pulse z s).hom = (z.hawser.cold s).seat D.encode :=
  z.main.pilot_hom hs (h.readyEncode w)
end

variable {s : Slot} {p : HPrime} {u : Mode}
variable (hs : z.main.Live s) (hp : z.main.Has p) (hu : z.main.Valid u)

include hs hp hu

lemma ballast :
    ((z.hawser.hot s p u).seat (weight • 1)).Bijective := by
  change (z.main.verY s p u u (z.hawser.map (weight • 1))).Bijective
  rw [map_weight]
  apply z.main.mahY_bij hs hp hu span_pos
  have log : hlog span = hlog pencilWidthN + hlog pencilWidthN := by
    have h : 0 < (pencilWidthN : ℝˢ) := by trop
    standardize with h
    rw [Nat.cast_mul, Real.log_mul h.ne' h.ne']
  unfold Square.Params.logSize
  rw [log, pencilWidthN_cast]; trop

lemma seat_bijective {A B : zMat z.Spect} (h : A*B = weight • 1) :
    ((z.hawser.hot s p u).seat A).Bijective ∧ ((z.hawser.hot s p u).seat B).Bijective := by
  have b := ballast hs hp hu

  change (z.main.verY s p u u (z.hawser.map (weight • 1))).Bijective at b
  rw [← h, z.hawser.map_mul, z.main.verY_mul hs hp hu hu hu (z.hawser.flies ..)
      (z.hawser.flies ..)] at b
  exact ⟨b.of_comp_outer,b.of_comp_inner⟩

lemma Valid.hotEncode (h : D.Valid t) (w : D.Sized) :
    ((z.hawser.hot s p u).seat D.encode).Bijective :=
  (seat_bijective hs hp hu (h.decode_encode w)).2

end Rotor
end OAI.NumberTheory.RankCircuits.Prism
