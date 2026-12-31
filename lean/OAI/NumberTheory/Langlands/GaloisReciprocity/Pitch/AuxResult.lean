module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Auxiliary
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PanelCharges
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.ClippedPriceTests
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.NegligibleParameters
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Soft

/-!
# Proof of the auxiliary recurrence interface
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Analysis.Langlands

open Filter _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame

namespace AuxiliaryRecurrence
variable {I : Type} {U : UFrame I} (s : Frame U) {g : I → Geo} {A : I → Alphabet}
  (y : ∀ i, (g i).F.board.Flag (A i)) (d : Side) (b : I → Box)
  (f : ∀ i, Forum (g i)) (R : I → ℝ)

structure Session : Prop where
  law : ∀ᶠ i in U.f, (g i).F.Sound
  mod : Moderate s.M (U.cls R)
  pos : 0 ≤ U.cls R
  range : ∀ᶠ i in U.f, (y i).InRange (-R i) (R i)
  round : ∀ᶠ i in U.f, Round (s i) (g i) (y i) (R i) (b i) d (f i)

namespace Session
variable {s y d b f R} (h : Session s y d b f R)
include h

lemma forum_sound : ∀ᶠ i in U.f, ((f i).stage (y i)).Sound :=
  h.round.mono fun _ hi => hi.valid.sound

lemma forum_size : s.Sized (fun i => ((f i).stage (y i)).point) :=
  Tame.sized ⟨R,h.mod,Soft.of_inRange
    (h.range.mono fun i hi => (f i).beam.flag_inRange hi)⟩

lemma panel_sound (X : ∀ i, Shape (g i).K) :
    ∀ᶠ i in U.f, ((g i).stage (y i) (X i)).Sound :=
  h.law.mono fun i hi => (g i).scene_sound hi.toSlotLaw _

lemma panel_size (X : ∀ i, Shape (g i).K) :
    s.Sized (fun i => ((g i).stage (y i) (X i)).point) :=
  Tame.sized ⟨R,h.mod,Soft.of_inRange
    (h.range.mono fun i hi => ((g i).F.reduce _).flag_inRange hi)⟩

lemma kept {t t' : ∀ i, Probe (g i) (A i)}
    (ht : Similar s t t') (ht' : ∀ᶠ i in U.f,
      Holds (s i) (g i) (y i) (R i) (b i) (f i) (t' i)) :
    s.Kept y b f t := by
  let X (i) := (g i).box .low (b i)
  obtain ⟨f1,f2⟩ := ht _ (fun i => (f i).addr 0) h.forum_sound h.forum_size
  obtain ⟨s1,s2⟩ := ht _ (fun _ => id) (h.panel_sound X) (h.panel_size X)
  refine cast_small (CostLE.antisymm (s1.trans ((CostLE.of_bound (small_fee h.mod) ?_).trans f2))
    (f1.trans ((CostLE.of_bound (small_fee h.mod) ?_).trans s2))) ?_
  · unfold eval
    ultra [ht'] with i hi
    exact sub_le_iff_le_add'.mp (abs_le.mp hi).2
  · unfold eval
    ultra [ht'] with i hi
    exact neg_le_sub_iff_le_add.mp (abs_le.mp hi).1
  · unfold eval
    ultra with i
    rfl

lemma returns : s.Return y d b f where
  valid := h.round.mono fun _ hi => hi.valid
  cost t {j} ht hj := by
    obtain ⟨r,t',mr,pr,ranged,sim⟩ := cap ht
    let X (i) := (g i).box d ((f i).target (j i))
    have f1 := (sim _ (fun i => (f i).addr (j i)) h.forum_sound h.forum_size).1
    have s2 := (sim _ (fun _ => id) (h.panel_sound X) (h.panel_size X)).2

    have small :=
      ((((num s 7).mul_negligible (small_width s)).mul_moderate
        ((num s 2).mul (h.mod.add mr))).mul_moderate mr).add
        ((small_slip h.mod h.pos).mul_moderate mr)
    refine f1.trans ((CostLE.of_bound small ?_).trans s2)
    unfold eval
    unfold Plays at hj
    ultra [h.round,hj,h.range,h.pos] with i hi hji hyi hri
    obtain ⟨_,br⟩ := hi.remote hji.1 hji.2
    have bd := (ranged i).mono (le_add_of_nonneg_left (a := r i) hri)
    exact br.cost (by have := pr i; positivity) (pr i)
      (base_range _ (widen_sym hyi (le_add_of_nonneg_right (pr i))) bd.basic)
      (ranged i).draw

  motion {B} D k {j} hd hj := by
    let X (i) := (g i).box d ((f i).target (j i))
    have mm := motion_moderate (h.panel_sound X) (h.panel_size X) hd k
    refine CostLE.of_bound (((small_width s).mul_moderate mm).add
      ((num s 2).mul_negligible (small_slip h.mod h.pos))) ?_
    unfold Plays at hj
    ultra [h.round,hj] with i hi hji
    obtain ⟨_,br⟩ := hi.remote hji.1 hji.2
    have e := br.motion (D i) (k i)
    rw [add_mul,one_mul, add_assoc] at e
    exact e

end Session

lemma dummy (g : Geo) (b : Box) : Nonempty (Forum g) :=
  ⟨{ p := ⟨2,Nat.prime_two⟩
     target := fun _ => b
     Pane := g.Addr
     addr := fun _ => id
     scene := g.scene (g.box .low b)
     beam := g.F.reduce _ }⟩

end AuxiliaryRecurrence

open AuxiliaryRecurrence

public theorem auxiliary_of_add (sub : PayAdd) : Auxiliary := by
  constructor
  intro I U s g A y d b allowed t₀ t₁ law nest budget ground mid mini supply good h₀ h₁
  obtain ⟨r₀,t₀',m₀,p₀,rg₀,s₀⟩ := cap h₀
  obtain ⟨r₁,t₁',m₁,p₁,rg₁,s₁⟩ := cap h₁
  obtain ⟨q,mq,budget⟩ := budget
  obtain ⟨r,mr,act⟩ := ground
  obtain ⟨P,hP,n,mn,pn⟩ := supply

  let R (i) := (s i).M + q i + r i + r₀ i + r₁ i
  have mod : Moderate s.M (U.cls R) := by
    have e : U.cls R = s.M + U.cls q + U.cls r + U.cls r₀ + U.cls r₁ := by
      unfold Frame.M
      ultra with i
      rfl
    rw [e]
    exact (((moderate_self.add mq).add mr).add m₀).add m₁

  have ex : ∀ᶠ i in U.f, ∃ f : Forum (g i),
      Round (s i) (g i) (y i) (R i) (b i) d f ∧ allowed i f.p ∧
      Holds (s i) (g i) (y i) (R i) (b i) f (t₀' i) ∧
      Holds (s i) (g i) (y i) (R i) (b i) f (t₁' i) ∧
      0 ≤ R i ∧ (y i).InRange (-(R i)) (R i) := by
    filter_upwards [s.large,law,nest,budget,act,mid,mini,hP,enough mn pn,good]
      with i large li ni bi ai mi mni pi sup gdi
    have := large.one
    have := ai.1
    have := bi.1
    have := p₀ i
    have := p₁ i
    have le : r i ≤ R i := by unfold R; linarith
    obtain ⟨f,fr,fp,k₀,k₁⟩ := finite_round sub li ni mi mni large
      (R := R i) (by unfold R; linarith) (bi.2.mono (by unfold R; linarith)) le ai
      (P i) (fun p hp => (pi p hp).1) (fun p hp => gdi p (pi p hp).2) sup
      ((rg₀ i).mono (by unfold R; linarith)) ((rg₁ i).mono (by unfold R; linarith))
    exact ⟨f,fr,(pi _ fp).2,k₀,k₁,ai.1.le.trans le,widen_sym (ai.range li) le⟩

  have := fun i => dummy (g i) (b i)
  obtain ⟨f,hf⟩ := U.eventually_exists.mp ex
  simp only [eventually_and] at hf
  obtain ⟨fr,fa,k₀,k₁,pos,range⟩ := hf
  have sess : Session s y d b f R :=
    ⟨law,mod,by ultra [pos] with i hi; exact hi, range, fr⟩
  exact ⟨f,sess.returns,fa,sess.kept s₀ k₀,sess.kept s₁ k₁⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
