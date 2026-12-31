module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Deforms
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.SampleTour
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Good.RampOrd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SampleVelocity
import OAI.NumberTheory.Langlands.Cyc.Branches
import OAI.NumberTheory.Langlands.Cyc.Near
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mood

/-! Sampling a spindle deformation gives a moving window. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.SkySample

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Mixed ArithmeticShtukas Jensen Cyc

variable [HaveSys]
  {B : Base} [SlopeTensor B.R] {p : Nat.Primes} [(B.prime p).Central]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  (s : SkySample (B.prime p) C)

private def toBL {X : B.R.Bundle} (x : (B.prime p).Lat X) : BL (s.rows.toTFun X) :=
  s.h.toLocalExact.bl ((B.prime p).formalLat _ x)

omit [HaveSys] in
private lemma mono_toBL {X : B.R.Bundle} : Monotone (s.toBL (X := X)) :=
  s.h.toLocalExact.mono.comp ((B.prime p).formalLat _).monotone

private lemma toBL_eq {A : Row B.R.B} {x y : (B.prime p).Lat A.bdl}
    (e : s.e.pt x = s.e.pt y) : s.toBL x = s.toBL y := by
  have h := congrArg (fun t => s.emb t) e
  rw [STFun.LocalTensor.emb_pt,STFun.LocalTensor.emb_pt] at h
  exact le_antisymm ((Row.point_le_point _).mp h.le) ((Row.point_le_point _).mp h.ge)

omit [HaveSys] in
private lemma toBL_window {X : B.R.Bundle} {x : (B.prime p).Lat X} {t}
    (h : 0 ≤ x ∧ x ≤ (B.prime p).scalarLat _ t) :
    (s.toBL x).move (-t) ∈ Set.Icc ((BL.base _).move (-t)) (BL.base _) := by
  have l := s.mono_toBL h.1
  have r := s.mono_toBL h.2
  have z : s.toBL (0 : (B.prime p).Lat X) = BL.base _ := by
    rw [toBL, Place.formalLat_zero]
    exact s.h.toLocalExact.bl_base _
  have sh (y : (B.prime p).Lat X) : s.toBL (shift y t) = (s.toBL y).move t := by
    rw [toBL, Place.formalLat_shift]
    exact s.h.toLocalExact.bl_move _ _
  rw [z] at l
  rw [Place.Lat.scalarLat_eq,sh,z] at r
  refine ⟨BL.move_le_move.mpr l, ?_⟩
  rw [← BL.move_le_move (t := t)]
  simpa using r

variable {w : Spindle B.R} {a : ℝ} {m : SoloLeg} {M : Marking B}
  (f : Deformation w M a p s.e m)
  {z y : K p} {t : ℝ}

public def legato (z : K p) (t : ℝ) : BL (s.rows.toTFun (w.X a)) :=
  (s.toBL (f.Y z t)).move (-t)

public lemma legato_window (ht : 0 ≤ t) (z) :
    s.legato f z t ∈ Set.Icc ((BL.base _).move (-t)) (BL.base _) :=
  s.toBL_window (f.window z t ht)

public lemma legato_close {q} (hz : Good z) (hy : Good y) (hc : Contact q z y)
    (ht : 0 ≤ t) (b : t < m.b * Real.exp m.x * q) :
    s.legato f z t = s.legato f y t := by
  rw [legato,legato,s.toBL_eq (f.agreement hz.1 hy.1 ht hc b)]

private lemma legato_pow (h : 0 < m.b) (hz : Good z) (ht : 0 ≤ t) (u) :
    s.legato f (pow u z) t = s.legato f z t := by
  obtain ⟨q,hq⟩ := exists_gt (t / (m.b * Real.exp m.x))
  exact s.legato_close f (hz.pow _) hz (contact_pow hz.1 u q) ht
    ((div_lt_iff₀' (mul_pos h (Real.exp_pos _))).mp hq)

private lemma legato_mark (ht : 0 ≤ t) (vT : (s.tour M).Valid) {U g}
    (hw : (s.tour M).mixer.watch U g) :
    MarkBL U g (fun z => s.legato f z (t * v z)) := by
  apply MarkBL.move _ (((harmOn_v.mono (vT.mixer.domain hw).2).const_mul t).neg)
  intro _
  let A := (w.X a).row f.pos
  change MarkOn (FB.system C) U g (fun z => (s.rows.row A).point (s.toBL (f.Y z (t * v z))))
  apply vT.mark _ hw
  rintro S V hv ⟨c,d,hc,hd,i⟩
  obtain ⟨H,hH⟩ := exists_gt (t*d)
  let r := (scale p.val).rad c
  have step : (fun z => s.e.pt (f.Y z (t*v z))) ∈ M p s.e S V A := by
    refine f.marked hv.toDomain hv.coord ((harmOn_v.mono hv.punct_sub).const_mul t)
      r H ((scale p.val).rad_pos _) ?_ ((mul_nonneg ht hd.le).trans_lt hH) ?_
    · simpa [r,BLine.Scale.rad] using (scale p.val).rad_anti hc
    · intro z hz
      have g := pt_mem_punct.mp (hv.punct_sub hz)
      obtain ⟨lo,hi⟩ := i _ hz
      exact ⟨g.rad.symm.trans_le ((scale p.val).rad_anti.antitone lo),
        mul_nonneg ht g.vpos.le,(mul_le_mul_of_nonneg_left hi ht).trans hH.le⟩
  exact ((vT.on hv.toDomain).markOn (mem_graphed s.emb step)).congr hv.isOpen
    fun _ _ => s.h.emb_pt s.e s.k _

public lemma legato_mood (h : 0 < m.b) (vT : (s.tour M).Valid) (ht : 0 ≤ t) :
    (s.tour M).mixer.Mood (fun z => s.legato f z (t*v z)) where
  mark hw u := by
    obtain ⟨o,i⟩ := vT.mixer.domain hw
    refine (s.legato_mark f ht vT hw).congr o ?_
    intro z hz
    have g := pt_mem_punct.mp (i hz)
    rw [Function.comp_apply,v_pow,s.legato_pow f h g (mul_nonneg ht g.vpos.le)]
  modest := by
    refine ⟨t,fun z hz => ?_⟩
    have w := mul_nonneg ht hz.vpos.le
    obtain ⟨lo,hi⟩ := s.legato_window f w z
    exact ⟨lo,by simpa using BL.move_mono hi w⟩
  tuneful := by
    obtain ⟨c,hc⟩ := exists_gt (t / (m.b * Real.exp m.x))
    obtain ⟨R,q,e⟩ := exists_near_contact p.val c
    refine fun ε he => ⟨R,q,fun z hz y hy => ?_⟩
    have l := lt_mul_of_one_lt_left hz.vpos q
    have k := mul_lt_mul_of_pos_right
      ((div_lt_iff₀' (mul_pos h (Real.exp_pos _))).mp hc) hz.vpos
    rw [mul_assoc _ c] at k
    dsimp only
    rw [hy.v_eq hz l, s.legato_close f (hy.good hz l) hz (e hz hy)
      (mul_nonneg ht hz.vpos.le) k, rdist_self]
    exact mul_nonneg he.le hz.vpos.le

variable [GenericKit.{0}] [LengthComplete C] [HaveCanSpec] [Full B.R]

omit [HaveSys] in
private lemma strip_toBL {X : B.R.Bundle} (x : X.Cut) (ht : 0 ≤ t) :
    (s.toBL ((B.prime p).canSpec.strip 0 t X x)).move (-t) =
      lamp ((B.prime p).canSpec.spGen s.h.toLocalExact X x) t := by
  have h : s.toBL _ = _ := (B.prime p).canSpec.bl_rect s.h X x ht
  rw [h,BL.move_move,add_neg_cancel,BL.move_zero]
  rfl

public lemma legato_sample (h : 0 < m.b) (ht : 0 ≤ t) (k u) :
    let L := (m.ramp w p a k).level
    let b i := lamp ((B.prime p).canSpec.spGen s.h.toLocalExact (w.X a) (L i)) t
    s.legato f (pow u (base p k)) t ∈ Set.Icc (b 1) (b 0) := by
  dsimp only
  rw [s.legato_pow f h (good_base _ _) ht,legato,s.toBL_eq (f.sample k ht),
    ← s.strip_toBL _ ht, ← s.strip_toBL _ ht]
  have g := f.good k
  constructor <;> apply BL.move_le_move.mpr <;> apply s.mono_toBL
  · apply (g.lub _ ht).1
    exact ⟨1,⟨zero_lt_one,le_rfl⟩,by simp only [one_mul]⟩
  · refine (g.lat_le_iff _ ht).mpr ?_
    intro i hi
    rw [← (B.prime p).canSpec.strip_inf_scalar (mul_nonneg hi.1.le ht)
      (mul_le_of_le_one_left ht hi.2)]
    apply inf_le_left.trans
    exact (B.prime p).canSpec.monotone_strip _ _ _ (g.anti ⟨le_rfl,zero_le_one⟩
      ⟨hi.1.le,hi.2⟩ hi.1.le)

end OAI.NumberTheory.Langlands.LatticeModifications.SkySample
