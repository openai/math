/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Unison
public import OAI.NumberTheory.RankCircuits.Harp.OnMotion
public import OAI.NumberTheory.RankCircuits.Harp.Words

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous
set_option synthInstance.maxSize 4096

variable {I J : NSA.Obj.{0}}

namespace Harp

variable {E : EC.Env}

@[internal] def Dyed (c : ToneSpace E ⟶ᵢ I) (u : Line E) :=
  ∀ p q, c p = c q → u p = u q

theorem tileColor_apply (p : ToneSpace E) : tileColor E p = ifst p := by standardize; rfl

theorem dyed_const (c : ToneSpace E ⟶ᵢ I) (a) : Dyed c (iconst _ a) := by
  standardize; intros; rfl

theorem dyed_patch (c : ToneSpace E ⟶ᵢ I) (x) : Dyed c (patchBook c x) := by
  classical
  intro p q h
  simp only [patchBook_apply,h]

theorem dyed_shade (v) : Dyed (tileColor E) (shade v) := by
  intro p q h
  rw [tileColor_apply,tileColor_apply] at h
  rw [shade_apply,shade_apply,h]

theorem Dyed.reprise {u} (a : Dyed (tileColor E) u) (s : Move) :
    Dyed (tileColor E) (reprise s u) := by
  intro p q h
  rw [tileColor_apply,tileColor_apply] at h
  rw [reprise_apply,reprise_apply]
  apply a
  simp only [tileColor_apply,moveTone_tile,h]

theorem Dyed.shade {u} (h : Dyed (tileColor E) u) : ∃ v, u = shade v := by
  standardize with h
  exact ⟨fun b => u (b,0),funext fun p => h _ _ rfl⟩

theorem Dyed.diagonal {u} (h : Dyed (tileColor E) u) (i j) (ne : i ≠ j) :
    play u i j = 0 := by
  obtain ⟨v,rfl⟩ := h.shade
  standardize with ne; classical
  rw [Rack.play_shade,Matrix.diagonal_apply,ite_eq_right ne]

end Harp

namespace Archive

open Arena Dynamo Harp

variable (z : Archive) [z.Ukulele]

def Mellow (c : ToneSpace z.E ⟶ᵢ I) (X : z.Z.Pt) :=
  ∀ u, Vivid u → Dyed c u → z.sound u X = X

abbrev Gentle : z.Z.Pt → Prop := z.Mellow (tileColor z.E)

variable {z} {c : ToneSpace z.E ⟶ᵢ I} {X Y : z.Z.Pt}

namespace Mellow

theorem mono (h : z.Mellow c X) {d : ToneSpace z.E ⟶ᵢ J}
    (m : ∀ p q, c p = c q → d p = d q) : z.Mellow d X :=
  fun u a k => h u a fun p q e => k p q (m p q e)

theorem zero : z.Mellow c 0 := fun _ _ _ => (z.sound _).map_zero

theorem const (s) : z.Mellow c (z.Z.const s) := fun _ _ _ => (z.sound _).map_const s

theorem shift (h : z.Mellow c X) (s) : z.Mellow c (X.shift s) := by
  intro u a k; rw [(z.sound u).map_shift,h u a k]

theorem sup (h : z.Mellow c X) (g : z.Mellow c Y) : z.Mellow c (X ⊔ Y) := by
  intro u a k; rw [(z.sound u).map_sup,h u a k,g u a k]

theorem inf (h : z.Mellow c X) (g : z.Mellow c Y) : z.Mellow c (X ⊓ Y) := by
  intro u a k; rw [(z.sound u).map_inf,h u a k,g u a k]

theorem play (h : z.Mellow c X) {f} (hf : f ∈ z.sounds) : z.Mellow c (f X) := by
  intro u a k
  change (z.sound u * f) X = _
  rw [(z.sounds_comm _ (z.mem_sounds a) _ hf).eq]
  exact congrArg f (h u a k)

theorem sound (h : z.Mellow c X) {u} (a : Vivid u) : z.Mellow c (z.sound u X) :=
  h.play (z.mem_sounds a)

theorem prox {L} (h : Loss.Mute z.sounds L) (w) {P : Pin → z.Z.Pt}
    (g : ∀ p, z.Mellow c (P p)) : z.Mellow c (L.prox w P) := by
  intro u a k
  rw [z.prox_sound h a]
  exact congrArg (L.prox w) (funext fun p => g p u a k)

theorem motion (h : z.Gentle X) (s) : z.Gentle (z.motion s X) := by
  intro u a k
  rw [z.sound_motion_apply a,h _ (a.reprise s) (k.reprise s)]

theorem shade (h : z.Gentle X) {v} (a : Vivid (shade v)) : z.sound (shade v) X = X :=
  h _ a (dyed_shade _)

end Mellow

theorem gentle_of_diagonal
    (h : ∀ A : ActorMat z.E, NF.Audition A → (∀ i j, i ≠ j → A i j = 0) →
      z.driveActor A X = X) : z.Gentle X :=
  fun _ a k => h _ a.audition k.diagonal

end Archive
end OAI.NumberTheory.RankCircuits
