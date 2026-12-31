module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Rectangle
import OAI.NumberTheory.Langlands.ED.Diagram.Rank
import OAI.NumberTheory.Langlands.ED.Ext
import OAI.NumberTheory.Langlands.WireSys.Sub.Intrinsic
import OAI.NumberTheory.Langlands.ED.Scalar.Ambient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Motion of rectangle vectors

The color rectangle summands lift to horizontal arithmetic, in a way
compatible with translation. Compare their ranks and height vectors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith MeasureTheory Filter Set
open scoped Ac

variable [Division] {d : Type} [Fintype d] {R S T : Arith}



variable [R.Full] {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)} {s : Scalar R} {close : Bool}
  {Y : Type} [MeasurableSpace Y] {P : R.N}

local notation "ρ" => D.sub.horiz close
local notation "ι" => WireSys.ArithModel.Resolution.realize (D.sub.horiz close)
local notation "σ" => D.sub.scalar s close


omit [Division] [R.Full] in
private theorem faithful (m : Arith.Map R S) : m.bundleAF.Faithful := by
  intro X Y f g eq
  apply R.faithful_gen
  apply m.faithfulG
  rw [← gen_post, ← gen_post, eq]

section

variable {B : LocalSlot D close P d Y} {F : FramedList (R.nIncl P) d Y}
  (h : Integral B.m)

include h
omit [TopologicalSpace G]

private theorem toAmbient (k : (realize D close B).IsIso F)
    (x : Mor P P) {E} (he : MeasurableSet E) :
    Carries (ι).bundleAF B.full F.full
      (rectangle B E ((ρ).F.map x))
      (rectangle F E (R.nIncl.map x)) :=
  (carries_post (ι).toTMap (ι).rank_eq ((ι).iso.app P)
    ((ι).iso.natural x) h he).seq
      (carries_iso k (integral_post _ _ _ h) he _)

private theorem toShift (z : TimeGroup G) (hr : (D.translate close z).PreservesRank)
    (k : (realize D close (shift D close z hr B)).IsIso F)
    (x : Mor P P) {E} (he : MeasurableSet E) :
    Carries ((D.translate close z).bundleAF.seq (ι).bundleAF) B.full F.full
      (rectangle B E ((ρ).F.map x))
      (rectangle F E (R.nIncl.map x)) :=
  (carries_post (D.translate close z).toTMap hr ((D.translate close z).iso.app P)
    ((D.translate close z).iso.natural x) h he).seq
      (toAmbient (integral_post _ _ _ h) k x he)

end

omit [R.Full] in
private theorem rank_isoOn {A B : Diagram d R.B} (h : A.IsoOn B univ) :
    brank (A 0) = brank (B 0) := by
  obtain ⟨u,v,_,_,he⟩ := h
  exact brank_iso ⟨u 0,v 0,(he 0 trivial).1,(he 0 trivial).2⟩

variable [PencilExtension.{0}] [Division.Laws] {z : TimeGroup G}

omit [TopologicalSpace G] in
private theorem lift_vector (hs : s.Valid)
    {B : Diagram d (D.sub.horiz close).R.B} {A : Diagram d R.B}
    (hb : (σ).Horizontal B) (ha : s.Horizontal A)
    (h : (B.post (ι).bundleAF).IsoOn A univ)
    (x : d → ℂ) :
    s.vec A x = D.sub.hvec s close B x := by
  classical
  rw [D.sub.coe_hvec s close hb]
  symm
  simpa using! ((D.sub.realize_similarity hs close).horiz hb).vec_compare hs ha h.compare x

omit [PencilExtension] [Division.Laws] in
private theorem horiz_shift (hs : s.Valid) (k : Motion D s close)
    {B : Diagram d (D.sub.horiz close).R.B} (hb : (σ).Horizontal B) :
    (σ).Horizontal (B.post (D.translate close z).bundleAF) := by
  have h := horizontal_post (D.translate close z).toTMap (k.rank z) (D.sub.scalar_valid hs close) hb
  have e : scalarPost σ (D.translate close z).toTMap = σ := by
    funext a
    exact (D.translate close z).mapUnit_base _
  rw [e] at h
  exact h

def boost (D : R.wires.SubRightAct (TimeGroup G)) (s : Scalar R) (close : Bool)
    (z : TimeGroup G) : (D.sub.height s close) →L[ℂ] (D.sub.height s close) :=
  (Real.sqrt (TimeGroup.scale z) : ℂ) • (D.heightAct s close).ρ z⁻¹

variable [StandardBorelSpace Y] {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
  [Group X] [MeasurableMul₂ X] [MeasurableInv X]
  {r : Label (R.nIncl P ⊗ₒ R.nIncl P) X} {u : Label (R.nIncl P) X}
  {F Fz : FramedList (R.nIncl P) d Y}

/-- A single rectangle in the split color meter has same mass before and
after translation, and its charge can be lifted compatibly. -/
theorem Cohere.rectangle_lift (h : Cohere D s close z F Fz)
    (K : Setting s r u) (k : Motion D s close)
    (hf : F.Valid s r) (hz : Fz.Valid s r)
    {E U} (he : MeasurableSet E) (hu : MeasurableSet U) (x : d → ℂ) :
    let I := E ×ˢ U
    (F.color u).law.real I = (Fz.color u).law.real I ∧
    ∃ v : D.sub.height s close,
      F.full.charge s (F.color u) x I = v ∧
      Fz.full.charge s (Fz.color u) x I = boost D s close z v := by
  intro I
  obtain ⟨B,hA,hp,i,i'⟩ := h
  have hB : (σ).Horizontal B.full := by
    apply hA.spect (D.sub.scalar_valid K.valid close)
    have e := brank_iso ((ι).iso.app P)
    exact lt_of_lt_of_eq K.edge.weak.pos (e.symm.trans ((ι).rank_eq _))
  let q : Mor P P := project u U
  let R₀ := rectangle B E ((ρ).F.map q)
  have ca := toAmbient (integral_proj hp) i q he
  have cz := toShift (integral_proj hp) z (k.rank z) (i' _) q he
  rw [show R.nIncl.map q = project u U from rfl, K.rectangle_eq hf he hu] at ca
  rw [show R.nIncl.map q = project u U from rfl, K.rectangle_eq hz he hu] at cz
  have ida : R₀ ≫ₐ R₀ = R₀ :=
    ca.idem (Diagram.proj_idem _ _ _) (faithful (ι).toMap)
  have hs := D.sub.scalar_valid K.valid close
  obtain ⟨a,ea⟩ := rectangle_summand hp (hB.determined hs) he ida
  rw [← ea] at ca cz
  have eq := Carries.slice _ _ ca ((K.full hf).determined K.valid)
  have eqz := Carries.slice _ _ cz ((K.full hz).determined K.valid)
  -- Compare whole rank to handle normalization
  have ra : brank (F.full 0) = brank (Fz.full 0) :=
    calc
      _ = brank (B.full 0) := (rank_isoOn ca.choose.isoOn).symm.trans ((ι).rank_eq _)
      _ = brank ((D.translate close z).bundleAF (B.full 0)) := (k.rank z _).symm
      _ = _ := ((ι).rank_eq _).symm.trans (rank_isoOn cz.choose.isoOn)
  have hb : brank (a.obj 0) =
      (F.color u).law.real I * brank (F.full 0) := by
    rw [← Diagram.measure_eq (A := F.full), ← (K.paints hf).slice_base (he.prod hu)]
    exact ((ι).rank_eq _).symm.trans (rank_isoOn eq)
  have ma : (F.color u).law.real I = (Fz.color u).law.real I := by
    apply mul_right_cancel₀ (K.full hf).pos.ne'
    rw [← hb, ra, ← Diagram.measure_eq (A := Fz.full),
      ← (K.paints hz).slice_base (he.prod hu)]
    exact (k.rank z _).symm.trans (((ι).rank_eq _).symm.trans (rank_isoOn eqz))
  refine ⟨ma, ?_⟩
  unfold Diagram.charge
  rw [← ma]
  rcases (measureReal_nonneg (μ := (F.color u).law) (s := I)).eq_or_lt with h0 | pos
  · exact ⟨0, by simp [← h0], by simp [← h0]⟩
  have ha : (σ).Horizontal a.obj :=
    ⟨a.pencil hB.pencil hs.effective, by rw [hb]; exact mul_pos pos (K.full hf).pos⟩
  have ha' := horiz_shift (z := z) K.valid k ha
  have f := (K.paints hf).slice_horizontal (K.full hf) K.valid (he.prod hu) pos
  have g := (K.paints hz).slice_horizontal (K.full hz) K.valid (he.prod hu)
    (lt_of_lt_of_eq pos ma)
  have ea := lift_vector K.valid ha f eq x
  have ez := lift_vector K.valid ha' g eqz x
  rw [k.action ha] at ez
  rw [ea, ez]
  exact ⟨(F.color u).law.real I • D.sub.hvec s close a.obj x, rfl,
    by rw [(boost ..).map_smul_of_tower]; rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
