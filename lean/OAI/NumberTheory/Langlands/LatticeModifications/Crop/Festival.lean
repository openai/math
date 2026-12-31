module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Singer.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.StageAPI
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Blades on vocal stages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open Real

section
open Set
variable {Leg : Type} {clk : ClockData Leg} {h : Chassis clk} (j : LeafJob h)

abbrev lateAt (a : ℝ) := j.amp * j.m.long a
abbrev earlyAt (a : ℝ) := j.amp * j.m.short a

lemma lateAt_pos {a} (ha : 0 < a) : 0 < lateAt j a := by
  unfold lateAt Micro.long; positivity

lemma lateAt_mem {a b} (h : a ∈ Ioc 0 b) :
    lateAt j a ∈ Icc 0 (lateAt j b) := by
  unfold lateAt Micro.long
  exact ⟨(lateAt_pos j h.1).le,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h.2 (by positivity)) (by positivity)⟩

lemma earlyAt_mem {a b} (h : a ∈ Ioc 0 b) :
    earlyAt j a ∈ Icc 0 (lateAt j b) := by
  have hm : 1 ≤ j.m.M := (Real.one_le_exp zero_le_one).trans j.m.gt.le
  have ha := h.1
  unfold earlyAt lateAt Micro.long Micro.short
  refine ⟨by positivity,mul_le_mul_of_nonneg_left (mul_le_mul ?_ h.2 ha.le
    (by positivity)) (by positivity)⟩
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)

end

open BLine ArithmeticIntersections.Reel FB Digit EN Lab Rates
open scoped Ac

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {Leg : Type} [Fintype Leg] {clk : ClockData Leg} {h : Chassis clk}
variable {ι : Type} {J : ι → LeafJob h} {σ : Type}

structure Festival (q : Singer R p C) (J : ι → LeafJob h) (σ : Type) where
  T : Theater (Hall p) (system C)
  stage : q.vocal.Stage q.choir T
  H : Hall p → ℝ
  harmonic : HarmOn T.U H
  A : ℝ
  pos : 0 < A
  range (z) : pt z ∈ T.U → H z ∈ Set.Ioc 0 A
  routes : Hall p → σ → Routes J p
  play (s) : BladeOn J T.study T.U A (routes · s)
  point : ∃ z, pt z ∈ T.U

namespace Festival

variable {q : Singer R p C} (f : Festival q J σ)

omit [Fintype Leg] in
lemma sight z (hz : pt z ∈ f.T.U) (s : σ) :
    BladeSight J (f.H z) (f.routes z s) (f.routes z s) :=
  ⟨(f.play s).sane z hz,(f.play s).bounded z hz,fun _ _ => Traj.See.refl ..⟩

@[instance_reducible] def pool : Pool where
  X := Hall p
  Token := σ → Routes J p
  admits z k := pt z ∈ f.T.U ∧ ∀ s, BladeSight J (f.H z) (f.routes z s) (k s)
  H := f.H
  same _ _ := False
  path _ := False
  tiny _ _ _ := False
  top := f.A
  exists_pair := let ⟨z,hz⟩ := f.point; ⟨z,f.routes z,hz,f.sight z hz⟩
  pos e := (f.range _ e.choose_spec.1).1
  bound e := (f.range _ e.choose_spec.1).2
  same_level := False.elim
  path_level := False.elim
  path_token := False.elim
  tiny_level := False.elim
  tiny_range := False.elim

@[instance_reducible] def season : Season (Hall p) (system C) f.pool where
  arc T x := T = f.T ∧ x = id
  data := by
    rintro T x ⟨rfl,rfl⟩
    exact ⟨f.stage.valid,f.stage.filmed,fun hz => ⟨_,hz,f.sight _ hz⟩,f.harmonic⟩

variable (s : σ) (i : ι)

def env (u) := (f.play s).plays i u |>.choose

@[instance_reducible] def lane : Lane f.pool (J i) p where
  loft := ⟨f.env s i,0⟩
  seat z u := straight (f.env s i u) (f.routes z s i u)
    (lateAt (J i) (f.H z)) (earlyAt (J i) (f.H z))
  route k := k s i

lemma correction z : (f.lane s i).correction z = 0 := by
  simp [Lane.correction,lane,straight,LeafJob.Loft.correction]

variable [PlayedAPI] [Digit.ShellAPI]

lemma color (u) {a} (ha : HarmOn f.T.U a)
    (bd : ∀ z, pt z ∈ f.T.U → a z ∈ Set.Icc 0 (lateAt (J i) f.A)) :
    (q.ink f.season).bright (fun z => repeated ((f.env s i u).point
      (q.choir.model ((J i).rate u)) (f.routes z s i u).M (a z))) := by
  obtain ⟨h,m⟩ := ((f.play s).plays i u).choose_spec
  obtain ⟨mr,si⟩ := q.matinee ((J i).rate u) (f.env s i u)
    f.stage (lateAt_pos _ f.pos) h m ha bd
  intro side
  exact
    { same := fun h => False.elim h
      bends := fun h => False.elim h
      signed := by rintro _ _ ⟨rfl,rfl⟩; exact mr.signed _
      still := by rintro _ _ ⟨rfl,rfl⟩; exact si }

lemma valid : (f.lane s i).Valid (q.ink f.season) q.choir where
  upper u := f.color s i u (a := fun z => lateAt (J i) (f.H z))
    ((f.harmonic.const_mul _).const_mul _) (fun _ hz => lateAt_mem _ (f.range _ hz))
  lower u := f.color s i u (a := fun z => earlyAt (J i) (f.H z))
    ((f.harmonic.const_mul _).const_mul _) (fun _ hz => earlyAt_mem _ (f.range _ hz))
  affine h := False.elim h
  tiny h := False.elim h
  pose {z k} e u := by
    have a := e.2 s
    have b := f.play s
    have l := (b.plays i u).choose_spec.1 z e.1
    exact ⟨a.sane i u,a.bounded i u,.inr
      ⟨_,b.sane z e.1 i u,b.bounded z e.1 i u,a.see i u,
        ⟨l.eq,l.bounds.mono (lateAt_mem _ (f.range z e.1)).2⟩,
        ⟨l.eq,l.bounds.mono (earlyAt_mem _ (f.range z e.1)).2⟩,rfl⟩⟩

end Festival

variable [Fintype ι] [VelocityKit.{0}]
  [PlayedAPI] [Digit.ShellAPI] [KnifeAPI] [StuntAPI] [PrepAPI]

lemma Festival.strike {q : Singer R p C} (f : Festival q J σ)
    {w ε} (n : Schedule J w 0 (1/4) ε) (air : Air J q.vox)
    {L : Lab K} (r : Parts L (fun i => (J i).lab R)) (s : σ) :
    Woven f.season w (q.row L) (roll J 0) 0 (fun k => strum q.vox J r (k s)) := by
  have k := q.show n f.stage.valid.conv air r (f.lane s) (fun i => f.valid s i)
    (fun i x _ => by simp [f.correction])
  convert! k using 1
  ext x
  simp [f.correction]

variable [SnapshotAPI] [ImageAPI]

lemma Singer.bladeAt (q : Singer R p C)
    {w ε} (n : Schedule J w 0 (1/4) ε) (he : 0 < ε) (air : Air J q.vox)
    {S V H Z b} (lights : q.vocal.Lights q.choir S V H Z b) :
    BladeAt q.vox J ε S V H Z b := by
  intro ad op sub hh A ha bd L r σ _ Q f g z pl
  by_cases x : ∃ y, pt y ∈ V
  swap
  · exact ⟨_,wpshOn_const 0,fun y hy => (x ⟨y,hy⟩).elim⟩
  obtain ⟨T,st,rfl,rfl,bg⟩ := lights ad op sub hh ⟨A,bd⟩
  let F : Festival q J σ := ⟨T,st,H,hh,A,ha,bd,z,pl,x⟩
  have := q.valid.scalar
  obtain ⟨u,hu,m⟩ := blade (n.blade he) (q.dim L)
    (F.strike n air r) (x := id) (T := T) ⟨rfl,rfl⟩
    (SnapshotAPI.rules st.valid) (ImageAPI.repertoire st.valid)
    (b := b) bg g f
  exact ⟨u,hu,fun v hv k hk => m v hv k ⟨hv,hk⟩⟩

universe u

lemma blades [FeedbackKit] {f : Fleet R p} {r : Screen R p}
    (hf : f.Rigorous) (lights : f.Lights r) : Screen.Blades.{u} r := by
  intro _ _ _ _ _ _ _ _ J jobs ε he
  filter_upwards [schedule jobs (le_refl 0) (by norm_num : (0:ℝ) < 1 / 4) le_rfl he,
    broadcast hf jobs] with i a b
  intro _ _ _ _ _ _ _ _ _ D S V H Z bg e
  obtain ⟨hd,q,rfl,v,l⟩ := lights e
  obtain ⟨w,n⟩ := a
  exact Singer.bladeAt ⟨q,v⟩ n he (b hd) l

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
