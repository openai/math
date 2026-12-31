module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.DeskCaps

/-! # Probe syntax for desk caps

Feed planes as primitive probes, one per arithmetic marker. At each micro stage
the operator of the probe is literally the matrix action of our micro cap.
Here we only need the single stripe case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open EN Sight ArithmeticGeometry.Langlands.Adic PageMatrix
open scoped Ac

variable {p : ℕ} [Fact p.Prime]

namespace Audio

variable (A : Type) [AddCommGroup A] {I K : Type} (u : K ↪ I)

abbrev Off := {i : I // i ∉ Set.range u}
def leg : Off u ↪ I := .subtype _

def joint : (I → A) ≃+ (K → A) × (Off u → A) where
  toFun x := (fetchPort u x, fetchPort (leg u) x)
  invFun z := sendPort u z.1 + sendPort (leg u) z.2
  map_add' _ _ := rfl
  left_inv x := by
    funext i
    simp only [Pi.add_apply]
    by_cases h : i ∈ Set.range u
    · obtain ⟨k, rfl⟩ := h
      have hn : u k ∉ Set.range (leg u) := by
        rintro ⟨j, hj⟩
        exact j.2 ⟨_, hj.symm⟩
      rw [sendPort_apply, sendPort_miss _ _ hn, add_zero, fetchPort_apply]
    · rw [sendPort_miss _ _ h, zero_add]
      exact (sendPort_apply (leg u) _ ⟨i, h⟩)
  right_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · funext k
      have hn : u k ∉ Set.range (leg u) := by
        rintro ⟨j, hj⟩
        exact j.2 ⟨_, hj.symm⟩
      change sendPort u a (u k) + sendPort (leg u) b (u k) = _
      rw [sendPort_apply, sendPort_miss _ _ hn, add_zero]
    · funext i
      have hn : leg u i ∉ Set.range u := i.2
      change sendPort u a (leg u i) + sendPort (leg u) b (leg u i) = _
      rw [sendPort_miss _ _ hn, sendPort_apply, zero_add]

lemma joint_inl :
    (joint A u).symm.toAddMonoidHom.comp (.inl _ _) = sendPort u := by
  apply AddMonoidHom.ext
  intro x
  change sendPort u x + (sendPort (leg u) 0 : I → A) = _
  rw [map_zero, add_zero]

lemma joint_fst :
    (AddMonoidHom.fst _ _).comp (joint A u).toAddMonoidHom = fetchPort u := rfl

lemma joint_snd :
    (AddMonoidHom.snd _ _).comp (joint A u).toAddMonoidHom = fetchPort (leg u) := rfl

variable [DecidableEq K]

def wire (k : K) (j : Off u) : (Off u → A) →+ (K → A) :=
  (AddMonoidHom.single _ k).comp (Pi.evalAddMonoidHom _ j)

def IsSample (d : Drift p) (g : d.T.X → AinfC p) : Prop :=
  ∀ n r, (fun x => ((g x).coeff n).val.val r) ∈ d.T.R

variable [Finite A] [PPow p A] [Fintype K] [Fintype I] {d : Drift p}
variable {J : Type} [Fintype J]
  (k : J → K) (j : J → Off u) (g : J → d.T.X → AinfC p)

@[reducible] def probe (hg : ∀ a, IsSample d (g a)) (s : ℝ) : Probe (I → A) d where
  T := K → A
  S := Off u → A
  page := (joint A u).toEquiv
  I := Unit
  J := J
  stripe := MeasureTheory.SimpleFunc.const _ ()
  level := s
  v a := wire A u (k a) (j a)
  coeff x a _ := g a x
  analytic a _ := hg a

variable (hg : ∀ a, IsSample d (g a)) [Env] {G : Geo finiteKit} [Control G] [Split G]
  {s : ℝ} (chip : WChip G p .base s) [DecidableEq I]

local notation "cast" => G.socket.castMap
local notation "P" => G.socket.grid A I
local notation "Q" => G.socket.grid A K

omit [PPow p A] in
lemma send_proj (b : K) : cast (sendPort u) ≫ₐ (Q).proj b = (P).proj (u b) := by
  rw [Socket.grid_proj, Socket.grid_proj, ← Socket.castMap_comp]
  exact congrArg _ (AddMonoidHom.ext (Crew.Station.Print.send_single u b))

omit [PPow p A] in
lemma fetch_incl (b : K) : (Q).incl b ≫ₐ cast (fetchPort u) = (P).incl (u b) := by
  rw [Socket.grid_incl, Socket.grid_incl, ← Socket.castMap_comp]
  rfl

omit [PPow p A] in
lemma actor_pad :
    (P).actor (paste u u 1) = cast (sendPort u) ≫ₐ cast (fetchPort u) := by
  rw [(P).actor_paste_route (Q) u u _ _ (send_proj A u) _ (fetch_incl A u)]
  rw [map_one, Mor.one_def, Mor.aid_seq]

lemma actor_slot (b : K) (c : Off u) (z : AinfC p) :
    (P).actor (Matrix.single (leg u c) (u b) (chip.act A z)) =
      cast (sendPort u) ≫ₐ
        (chip.act (K → A) z ≫ₐ cast (wire A u b c)) ≫ₐ cast (fetchPort (leg u)) := by
  have e :
      cast (wire A u b c) ≫ₐ cast (fetchPort (leg u)) =
      (Q).proj b ≫ₐ (P).incl (leg u c) := by
    rw [Socket.grid_proj, Socket.grid_incl, ← Socket.castMap_comp, ← Socket.castMap_comp]
    rfl
  have f : chip.act (K → A) z ≫ₐ (Q).proj b = (Q).proj b ≫ₐ chip.act A z :=
    chip.act_natural _ z
  rw [BiproData.On.actor_single, Mor.seq_assoc, e,
      ← Mor.seq_assoc (chip.act _ z), f, Mor.seq_assoc, ← Mor.seq_assoc (cast _),
      send_proj]

local notation "p₀" => probe A u k j g hg s

omit [DecidableEq I] in
lemma probe_arrow (x : d.T.X) :
    (p₀).arrow chip x =
      ∑ a : J, chip.act (K → A) (g a x) ≫ₐ cast (wire A u (k a) (j a)) := by
  unfold Probe.arrow
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (· ≫ₐ _) (chip.paint_const _ _ _)

lemma probe_matrix (x : d.T.X) :
    cast (joint A u).symm.toAddMonoidHom ≫ₐ
        (p₀).matrix chip x ≫ₐ cast (joint A u).toAddMonoidHom =
      (P).actor (paste u u 1 +
        ∑ a : J, Matrix.single (leg u (j a)) (u (k a)) (chip.act A (g a x))) := by
  rw [Probe.matrix, Mor.seq_assoc, ← Mor.seq_assoc,
      ← Socket.castMap_comp, joint_inl]
  rw [Mor.add_seq, Mor.seq_assoc,
      ← Socket.castMap_comp, joint_fst, ← Socket.castMap_comp, joint_snd]
  rw [Mor.seq_add, map_add, actor_pad, probe_arrow, Mor.sum_seq, Mor.seq_sum, map_sum]
  simp_rw [actor_slot]

end Audio

variable {Z : Type} {J : ℕ}

structure Tone (B : Blocks p) (Z : Type) (d : Drift p) where
  q : d.T.X → Matrix B.U B.Y (AinfC p)
  r : d.T.X → Matrix B.U Z (AinfC p)
  q_ok (i j) : Audio.IsSample d (fun x => q x i j)
  r_ok (i j) : Audio.IsSample d (fun x => r x i j)

namespace Tone

variable {B : Blocks p} {d : Drift p} {z : Z ↪ B.Ax J}
variable (h : Allowed z) (f : Tone B Z d)

def wire (h : Allowed z) (s : B.U × (B.Y ⊕ Z)) : Audio.Off (B.iu J) :=
  s.2.elim
    (fun i => ⟨B.iy J i, by rintro ⟨j, e⟩; exact B.apart_uy J j i e⟩)
    (fun a => ⟨z a, by rintro ⟨j, e⟩; exact (h a).2 j e.symm⟩)

def signal (s : B.U × (B.Y ⊕ Z)) (x : d.T.X) : AinfC p :=
  s.2.elim (f.q x s.1) (f.r x s.1)

lemma ok (s) : Audio.IsSample d (f.signal s) := by
  rcases s with ⟨i, j|a⟩
  · exact f.q_ok i j
  · exact f.r_ok i a

end Tone

namespace Crew

variable [Env] {B : Blocks p} {t : Run} (C : Crew B t J)
variable {z : Z ↪ B.Ax J} [Fintype Z] {d : Drift p}

@[implicit_reducible] def probe (n : ℕ) (h : Allowed z) (f : Tone B Z d) :=
  Audio.probe (t.UnitCell p n) (B.iu J) Prod.fst (Tone.wire h) f.signal f.ok (C.level n)

variable (n : ℕ) (h : Allowed z) (f : Tone B Z d) (x : d.T.X)
local notation "Jt" => Audio.joint (t.UnitCell p n) (B.iu J)

lemma probe_actor :
    ((C.socket n).castMap (Jt).symm.toAddMonoidHom ≫ₐ
      (C.probe n h f).matrix ((C.cab n).chip _) x ≫ₐ
      (C.socket n).castMap (Jt).toAddMonoidHom) =
    C.mic _ n (C.micCap z n (f.q x) (f.r x)) := by
  refine (Audio.probe_matrix (t.UnitCell p n) (B.iu J)
    Prod.fst (Tone.wire h) f.signal f.ok ((C.cab n).chip (C.level n)) x).trans ?_
  apply congrArg (C.mic _ n)
  rw [micCap, Blocks.cloud, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib, ← add_assoc,
    paste_eq_sum (B.iy J), paste_eq_sum z]
  rfl

end Crew

/-- To be discharged by additive pole identification. -/
class AudioAPI : Prop where
  micRay [Env] {p : ℕ} [Fact p.Prime] {B : Blocks p} {t : Run} {J : ℕ}
    (C : Crew B t J)
    {Z : Type} [Fintype Z] {z : Z ↪ B.Ax J} {d : Drift p}
    (n : ℕ) (h : Allowed z) (f : Tone B Z d) (x : d.T.X) :
    (C.cab n).ray (C.probe n h f) x = C.micRay z n (f.q x) (f.r x)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
