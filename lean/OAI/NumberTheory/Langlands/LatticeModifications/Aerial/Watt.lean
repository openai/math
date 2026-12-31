module

public import OAI.NumberTheory.Langlands.LatticeModifications.Booster
public import OAI.CategoryTheory.Langlands.TensorInterchange

/-!
# Spectator amplitude

Power packaging: arbitrary target aerial with specified bundle isomorphisms,
and with unit exactly scaled by spectator rank. Splits powered with arbitrary
spectator factorizations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aerial

open CategoryTheory.Langlands


open scoped Ac

universe u
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {X Y Z : Aerial C}

variable {E F G : Booster C}

def Sends.boost (s : Sends X Y Z) (f : E.Feeds F G) :
    Sends (X.boost E) (Y.boost F) (Z.boost G) where
  send i := (s.send i ⊗ₐ (f.feed i).hom) ≫ₐ (tInterchange ..).hom

structure Watt (X : Aerial C) where
  target : Aerial C
  gain : Booster C
  plug (i) : IsoA ((X.boost gain).bundle i) (target.bundle i)
  unit (i) : target.unit i = (X.boost gain).unit i

variable (a : Watt X) (b : Watt Y) (c : Watt Z)

def Sends.watt (s : Sends X Y Z) (f : a.gain.Feeds b.gain c.gain) :
    Sends a.target b.target c.target where
  send i := (c.plug i).inv ≫ₐ (s.boost f).send i ≫ₐ (a.plug i).hom ⊗ₐ (b.plug i).hom

def boosted (X : Aerial C) (E : Booster C) : Watt X :=
  ⟨X.boost E, E, fun _ => .refl _, fun _ => rfl⟩

@[simp]
lemma Sends.watt_boosted (s : Sends X Y Z) (f : E.Feeds F G) :
    s.watt (X.boosted E) (Y.boosted F) (Z.boosted G) f = s.boost f := by
  simp [Sends.watt, boosted]

namespace Watt

variable (v : Viewport U)

def link (i) : IsoA (X.bus v i ⊗ₒ win (v.W i) (a.gain.bundle i)) (a.target.bus v i) :=
  (win _).iso (a.plug i)

/-- Power on raw cuts -/
def pulse (i) (x : Sb (X.bus v i)) : Sb (a.target.bus v i) :=
  (a.link v i).hom.push (speaker (v.W i) (a.gain.bundle i) x)

lemma pulse_sup (i) (x y : Sb (X.bus v i)) :
    a.pulse v i (x ⊔ y) = a.pulse v i x ⊔ a.pulse v i y := by
  simp [pulse, speaker_sup, Mor.push_sup]

lemma pulse_top (i) : a.pulse v i ⊤ = ⊤ := by
  rw [pulse, speaker_top, Mor.push_top, (a.link v i).hom_epic.range]

lemma pulse_bot (i) : a.pulse v i ⊥ = ⊥ := by
  rw [pulse, speaker_bot, Mor.push_bot]

lemma pulse_tau (i) (t : ℝ) (x : Sb (X.bus v i)) :
    a.pulse v i ((tau t _).push x) = (tau t _).push (a.pulse v i x) := by
  rw [pulse, pulse, speaker_tau, ← Mor.seq_push, ← Mor.seq_push, tau_nat]

lemma sound_scale (i) :
    (a.target.sound v).scale i = (X.sound v).scale i * a.gain.rank i := by
  rw [← Aerial.sound_scale]
  exact congrArg (v.width i * ·) (a.unit i)

variable [∀ i, Subsingleton (Eval (C i))]

lemma pulse_inf (i) (x y : Sb (X.bus v i)) :
    a.pulse v i (x ⊓ y) = a.pulse v i x ⊓ a.pulse v i y := by
  rw [pulse, pulse, pulse, speaker_inf _ (killed_win ..), (a.link v i).hom_monic.push_inf]

lemma pulse_gap (i) (x y : Sb (X.bus v i)) :
    gap (a.pulse v i x) (a.pulse v i y) = gap x y * a.gain.rank i := by
  refine Eq.trans ?_ (gap_speaker (a.gain.bundle i) (killed_win ..) x y)
  apply le_antisymm (Mor.gap_push ..)
  refine le_trans ?_ ((a.link v i).inv.gap_push ..)
  simp [← Mor.seq_push]

variable [Serre.Available.{u}]

lemma lift_gap (x y : ∀ i, Sb (X.bus v i)) :
    (elen _).eGap (a.target.sub v (fun i => a.pulse v i (x i)))
      (a.target.sub v (fun i => a.pulse v i (y i))) =
      (elen _).eGap (X.sub v x) (X.sub v y) := by
  refine tendsto_nhds_unique ((a.target.sound v).tendsto_eGap _ _) ?_
  refine ((X.sound v).tendsto_eGap x y).congr (fun i => ?_)
  rw [pulse_gap, sound_scale, mul_div_mul_right _ _ (a.gain.pos i).ne']

abbrev patch (x : ∀ i, Sb (X.bus v i)) := fun i => a.pulse v i (x i)

lemma lift_le (x y : ∀ i, Sb (X.bus v i)) :
    a.target.sub v (patch a v x) ≤ a.target.sub v (patch a v y) ↔
      X.sub v x ≤ X.sub v y := by
  rw [← (elen_faithful _).eGap_eq_zero, lift_gap, (elen_faithful _).eGap_eq_zero]

def play (x : Sb (X.base v)) : Sb (a.target.base v) :=
  a.target.sub v (patch a v ((X.sound v).sub_surjective x).choose)

lemma play_sub (x : ∀ i, Sb (X.bus v i)) :
    a.play v (X.sub v x) = a.target.sub v (patch a v x) := by
  rw [play, le_antisymm_iff, lift_le, lift_le, ← le_antisymm_iff]
  exact ((X.sound v).sub_surjective (X.sub v x)).choose_spec

lemma play_eGap (x y : Sb (X.base v)) :
    (elen _).eGap (a.play v x) (a.play v y) = (elen _).eGap x y := by
  obtain ⟨x, rfl⟩ := (X.sound v).sub_surjective x
  obtain ⟨y, rfl⟩ := (X.sound v).sub_surjective y
  rw [play_sub, play_sub, lift_gap]

lemma play_le (x y : Sb (X.base v)) :
    a.play v x ≤ a.play v y ↔ x ≤ y := by
  rw [← (elen_faithful _).eGap_eq_zero, play_eGap, (elen_faithful _).eGap_eq_zero]

lemma play_sup (x y : Sb (X.base v)) :
    a.play v (x ⊔ y) = a.play v x ⊔ a.play v y := by
  obtain ⟨x, rfl⟩ := (X.sound v).sub_surjective x
  obtain ⟨y, rfl⟩ := (X.sound v).sub_surjective y
  rw [← Sound.sub_sup, play_sub, play_sub, play_sub, ← Sound.sub_sup]
  exact congrArg _ (funext fun i => a.pulse_sup v i (x i) (y i))

lemma play_inf (x y : Sb (X.base v)) :
    a.play v (x ⊓ y) = a.play v x ⊓ a.play v y := by
  obtain ⟨x, rfl⟩ := (X.sound v).sub_surjective x
  obtain ⟨y, rfl⟩ := (X.sound v).sub_surjective y
  rw [← Sound.sub_inf, play_sub, play_sub, play_sub, ← Sound.sub_inf]
  exact congrArg _ (funext fun i => a.pulse_inf v i (x i) (y i))

lemma play_top : a.play v ⊤ = ⊤ := by
  rw [← (X.sound v).sub_top, play_sub]
  refine Eq.trans (congrArg _ ?_) ((a.target.sound v).sub_top)
  exact funext fun i => a.pulse_top v i

lemma play_bot : a.play v ⊥ = ⊥ := by
  rw [← (X.sound v).sub_bot, play_sub]
  refine Eq.trans (congrArg _ ?_) ((a.target.sound v).sub_bot)
  exact funext fun i => a.pulse_bot v i

lemma play_sb (x : Sb (X.base v)) :
    (elen _).sb (a.play v x) = (elen _).sb x := by
  rw [← (elen _).eGap_bot, ← a.play_bot v, play_eGap, (elen _).eGap_bot]

lemma play_push (x : Sb (X.base v)) (t : ℝ) :
    a.play v (((X.shutter v).op t).push x) =
      ((a.target.shutter v).op t).push (a.play v x) := by
  obtain ⟨x, rfl⟩ := (X.sound v).sub_surjective x
  change a.play v (((X.sound v).map
    (fun i => tau (v.width i * t) (X.bus v i))).push _) =
      ((a.target.sound v).map
        (fun i => tau (v.width i * t) (a.target.bus v i))).push _
  rw [← Sound.sub_push, play_sub, play_sub, ← Sound.sub_push]
  exact congrArg _ (funext fun i => a.pulse_tau v i _ (x i))

def record (x : X.Pic v) : a.target.Pic v :=
  ⟨a.play v x.val, by rw [play_sb]; exact x.lt⟩

lemma record_val (x : X.Pic v) :
    (a.record v x).val = a.play v x.val := rfl

lemma rk_record (x : X.Pic v) : rk (a.record v x) = rk x := by
  rw [Snapshot.rk_eq, record_val, play_sb]
  rfl

lemma gap_record (x y : X.Pic v) :
    gap (a.record v x) (a.record v y) = gap x y := by
  rw [Snapshot.gap_val, record_val, record_val, play_eGap, Snapshot.gap_val]

lemma record_le (x y : X.Pic v) :
    a.record v x ≤ a.record v y ↔ x ≤ y :=
  a.play_le v x.val y.val

lemma record_bot : a.record v ⊥ = ⊥ := Snapshot.ext (a.play_bot v)

lemma record_sup (x y : X.Pic v) :
    a.record v (x ⊔ y) = a.record v x ⊔ a.record v y :=
  Snapshot.ext (a.play_sup v x.val y.val)

lemma record_inf (x y : X.Pic v) :
    a.record v (x ⊓ y) = a.record v x ⊓ a.record v y :=
  Snapshot.ext (a.play_inf v x.val y.val)

lemma record_lower (x : X.Pic v) (t : ℝ) :
    a.record v (lower t x) = lower t (a.record v x) :=
  Snapshot.ext (a.play_push v x.val t)

omit [∀ i, Subsingleton (Eval (C i))] [Serre.Available.{u}] in
lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Aerial.boosted_pulse (E : Booster C) (i) (x : Sb (X.bus v i)) :
    (X.boosted E).pulse v i x = speaker (v.W i) (E.bundle i) x := by
  rw [pulse]
  have e : ((X.boosted E).link v i).hom = aid _ :=
    (win (v.W i)).map_aid _
  rw [e]
  exact Mor.aid_push _

end Watt

end OAI.NumberTheory.Langlands.LatticeModifications.Aerial
