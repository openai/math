module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Watt
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesDepot

/-!
# Cords

Amplification by a booster on arbitrary buses (esp. packed).
Generalizes Watt.play; proofs adapted.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Depths
open scoped Ac

universe u
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {X : Aerial C}

namespace Lucent

/-- A family and its powered counterpart in a Watt setting. -/
structure Cord (v : Viewport U) (b : X.Watt) where
  src : ∀ i, C i
  tgt : ∀ i, C i
  killed (i) : Killed (v.W i) (src i)
  link (i) : IsoA (src i ⊗ₒ win (v.W i) (b.gain.bundle i)) (tgt i)

namespace Cord
variable {v : Viewport U} {b : X.Watt} (a : Cord v b)

/-- Power on raw cuts -/
def pulse (i) (x : Sb (a.src i)) : Sb (a.tgt i) :=
  (a.link i).hom.push (speaker (v.W i) (b.gain.bundle i) x)

lemma pulse_sup (i) (x y : Sb (a.src i)) :
    a.pulse i (x ⊔ y) = a.pulse i x ⊔ a.pulse i y := by
  simp [pulse, speaker_sup, Mor.push_sup]

lemma pulse_top (i) : a.pulse i ⊤ = ⊤ := by
  rw [pulse, speaker_top, Mor.push_top, (a.link i).hom_epic.range]

lemma pulse_bot (i) : a.pulse i ⊥ = ⊥ := by
  rw [pulse, speaker_bot, Mor.push_bot]

lemma pulse_tau (i) (t : ℝ) (x : Sb (a.src i)) :
    a.pulse i ((tau t _).push x) = (tau t _).push (a.pulse i x) := by
  rw [pulse, pulse, speaker_tau, ← Mor.seq_push, ← Mor.seq_push, tau_nat]

variable [∀ i, Subsingleton (Eval (C i))]

lemma pulse_inf (i) (x y : Sb (a.src i)) :
    a.pulse i (x ⊓ y) = a.pulse i x ⊓ a.pulse i y := by
  rw [pulse, pulse, pulse, speaker_inf _ (a.killed i), (a.link i).hom_monic.push_inf]

lemma pulse_gap (i) (x y : Sb (a.src i)) :
    gap (a.pulse i x) (a.pulse i y) = gap x y * b.gain.rank i := by
  refine Eq.trans ?_ (gap_speaker (b.gain.bundle i) (a.killed i) x y)
  apply le_antisymm (Mor.gap_push ..)
  refine le_trans ?_ ((a.link i).inv.gap_push ..)
  simp [← Mor.seq_push]

variable [Serre.Available.{u}]

lemma lift_gap (x y : ∀ i, Sb (a.src i)) :
    (elen _).eGap ((b.target.sound v).sub (X := a.tgt) (fun i => a.pulse i (x i)))
      ((b.target.sound v).sub (X := a.tgt) (fun i => a.pulse i (y i))) =
      (elen _).eGap ((X.sound v).sub (X := a.src) x) ((X.sound v).sub (X := a.src) y) := by
  refine tendsto_nhds_unique ((b.target.sound v).tendsto_eGap _ _) ?_
  refine ((X.sound v).tendsto_eGap x y).congr (fun i => ?_)
  rw [pulse_gap, b.sound_scale, mul_div_mul_right _ _ (b.gain.pos i).ne']

abbrev patch (x : ∀ i, Sb (a.src i)) := fun i => a.pulse i (x i)

lemma lift_le (x y : ∀ i, Sb (a.src i)) :
    (b.target.sound v).sub (X := a.tgt) (patch a x) ≤
      (b.target.sound v).sub (X := a.tgt) (patch a y) ↔
      (X.sound v).sub (X := a.src) x ≤ (X.sound v).sub (X := a.src) y := by
  rw [← (elen_faithful _).eGap_eq_zero, lift_gap, (elen_faithful _).eGap_eq_zero]

def play (x : Sb ((X.sound v).base a.src)) : Sb ((b.target.sound v).base a.tgt) :=
  (b.target.sound v).sub (X := a.tgt) (patch a ((X.sound v).sub_surjective x).choose)

lemma play_sub (x : ∀ i, Sb (a.src i)) :
    a.play ((X.sound v).sub (X := a.src) x) = (b.target.sound v).sub (X := a.tgt) (patch a x) := by
  rw [play, le_antisymm_iff, lift_le, lift_le, ← le_antisymm_iff]
  exact ((X.sound v).sub_surjective ((X.sound v).sub (X := a.src) x)).choose_spec

lemma play_eGap (x y : Sb ((X.sound v).base a.src)) :
    (elen _).eGap (a.play x) (a.play y) = (elen _).eGap x y := by
  obtain ⟨x, rfl⟩ := (X.sound v).sub_surjective x
  obtain ⟨y, rfl⟩ := (X.sound v).sub_surjective y
  rw [play_sub, play_sub, lift_gap]

lemma play_le (x y : Sb ((X.sound v).base a.src)) :
    a.play x ≤ a.play y ↔ x ≤ y := by
  rw [← (elen_faithful _).eGap_eq_zero, play_eGap, (elen_faithful _).eGap_eq_zero]

lemma play_sup (x y : Sb ((X.sound v).base a.src)) :
    a.play (x ⊔ y) = a.play x ⊔ a.play y := by
  obtain ⟨x, rfl⟩ := (X.sound v).sub_surjective x
  obtain ⟨y, rfl⟩ := (X.sound v).sub_surjective y
  rw [← Sound.sub_sup, play_sub, play_sub, play_sub, ← Sound.sub_sup]
  exact congrArg _ (funext fun i => a.pulse_sup i (x i) (y i))

lemma play_inf (x y : Sb ((X.sound v).base a.src)) :
    a.play (x ⊓ y) = a.play x ⊓ a.play y := by
  obtain ⟨x, rfl⟩ := (X.sound v).sub_surjective x
  obtain ⟨y, rfl⟩ := (X.sound v).sub_surjective y
  rw [← Sound.sub_inf, play_sub, play_sub, play_sub, ← Sound.sub_inf]
  exact congrArg _ (funext fun i => a.pulse_inf i (x i) (y i))

lemma play_top : a.play ⊤ = ⊤ := by
  rw [← (X.sound v).sub_top, play_sub]
  refine Eq.trans (congrArg _ ?_) ((b.target.sound v).sub_top)
  exact funext fun i => a.pulse_top i

lemma play_bot : a.play ⊥ = ⊥ := by
  rw [← (X.sound v).sub_bot, play_sub]
  refine Eq.trans (congrArg _ ?_) ((b.target.sound v).sub_bot)
  exact funext fun i => a.pulse_bot i

lemma play_sb (x : Sb ((X.sound v).base a.src)) :
    (elen _).sb (a.play x) = (elen _).sb x := by
  rw [← (elen _).eGap_bot, ← a.play_bot, play_eGap, (elen _).eGap_bot]

lemma play_push (x : Sb ((X.sound v).base a.src)) (t : ℝ) :
    a.play ((((X.sound v).shutter a.src).op t).push x) =
      (((b.target.sound v).shutter a.tgt).op t).push (a.play x) := by
  obtain ⟨x, rfl⟩ := (X.sound v).sub_surjective x
  change a.play (((X.sound v).map
    (fun i => tau (v.width i * t) (a.src i))).push _) =
      ((b.target.sound v).map
        (fun i => tau (v.width i * t) (a.tgt i))).push _
  rw [← Sound.sub_push, play_sub, play_sub, ← Sound.sub_push]
  exact congrArg _ (funext fun i => a.pulse_tau i _ (x i))

def record (x : (X.sound v).Pic a.src) : (b.target.sound v).Pic a.tgt :=
  ⟨a.play x.val, by rw [play_sb]; exact x.lt⟩

lemma record_val (x : (X.sound v).Pic a.src) :
    (a.record x).val = a.play x.val := rfl

lemma rk_record (x : (X.sound v).Pic a.src) : rk (a.record x) = rk x := by
  rw [Snapshot.rk_eq, record_val, play_sb]
  rfl

lemma gap_record (x y : (X.sound v).Pic a.src) :
    gap (a.record x) (a.record y) = gap x y := by
  rw [Snapshot.gap_val, record_val, record_val, play_eGap, Snapshot.gap_val]

lemma record_le (x y : (X.sound v).Pic a.src) :
    a.record x ≤ a.record y ↔ x ≤ y :=
  a.play_le x.val y.val

lemma record_bot : a.record ⊥ = ⊥ := Snapshot.ext (a.play_bot)

lemma record_sup (x y : (X.sound v).Pic a.src) :
    a.record (x ⊔ y) = a.record x ⊔ a.record y :=
  Snapshot.ext (a.play_sup x.val y.val)

lemma record_inf (x y : (X.sound v).Pic a.src) :
    a.record (x ⊓ y) = a.record x ⊓ a.record y :=
  Snapshot.ext (a.play_inf x.val y.val)

lemma record_lower (x : (X.sound v).Pic a.src) (t : ℝ) :
    a.record (lower t x) = lower t (a.record x) :=
  Snapshot.ext (a.play_push x.val t)

end Cord
end Lucent

open Lucent

def Aerial.Watt.line (b : X.Watt) (v : Viewport U) : Cord v b where
  src := X.bus v
  tgt := b.target.bus v
  killed _ := killed_win ..
  link := b.link v

def Depot.cord (P : Depot I) (v : Viewport U) (b : X.Watt) : Cord v b where
  src := P.bus v X
  tgt := P.bus v b.target
  killed i := by
    rw [killed_iff_tau]
    apply bipro.ext_out
    intro r
    have h : tau (v.W i) (X.bus v i) = 0 := killed_iff_tau.mp (killed_win ..)
    rw [← tau_nat, h, Mor.zero_seq, Mor.seq_zero]
  link i := ((tRight _).biproIso _).trans (bipro.iso (fun _ => b.link v i))

end OAI.NumberTheory.Langlands.LatticeModifications
