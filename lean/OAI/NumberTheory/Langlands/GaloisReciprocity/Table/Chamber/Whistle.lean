module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.ReedMove
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Glides.Swivel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Charge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bell.BellCuts
import OAI.NumberTheory.Langlands.Biscore.BiscoreOps

/-!
# Positive chamber as a command
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Chamber

variable {t : Terrain} (d : Desk t) {R : Type} [CommRing R] {k : ℕ}

/-- A chamber of positive variance; its column yields a command. -/
structure Whistle (C : Chamber R k d.F.Single)
    (c : Nat.Primes → ℤ → R) (r q : ℝ) : Prop where
  hq : 0 < q
  sound : C.Sound r q
  play : C.Play d c

variable {d} [Finite R] [Nontrivial R]

namespace Whistle
variable {C : Chamber R k d.F.Single} {c : Nat.Primes → ℤ → R} {r q : ℝ}
  (w : Whistle d C c r q)

section
include w

lemma axis (i) : Bell (C.axis i).pos q := by
  simpa using (show Bell _ (spanLen _ * q) from w.sound.X_bell (block {i}))

lemma col : Bell C.F.pos q :=
  Bell.neg (P:=-C.F) (by rw [Biscore.flip_pos,w.sound.F_pole]; exact w.axis _)

lemma row (a u h) : Bell (C.D a u h).pos q :=
  Bell.neg (P:=-(C.D _ _ _))
    (by rw [Biscore.flip_pos,w.sound.D_pole]; exact (w.axis _).neg)
end

def width (n : ℕ) : ℝ := (n+1 : ℝ)⁻¹

lemma wp (n) : 0 < width n := by unfold width; positivity

def key (n i : ℕ) : ℝ := width n * i - n

def limit (n : ℕ) := n*(2*(n+1))

lemma key_step (n i) : key n (i+1) = key n i + width n := by
  unfold key
  push_cast
  ring

lemma key_limit (n) : key n (limit n) = n := by
  unfold key width limit
  push_cast
  field_simp
  ring

def reed (w : Whistle d C c r q) (n : ℕ) : ReedOne d.F where
  hi i := (C.axis .u).pos.ge (key n i)
  src i := (C.axis .u).neg.ge (-key n i)
  dst i := C.F.pos.ge (-key n i)
  left _ := ((w.axis _).compl w.hq _).symm
  right i := by
    simpa only [neg_neg,w.sound.F_pole] using w.col.compl w.hq (-key n i)
  step _ := Score.ge_antitone _ (by rw [key_step]; exact le_add_of_nonneg_right (wp _).le)

def cmd (w : Whistle d C c r q) : Command d.F := Reed.breath w.reed limit

lemma hi (n i) : d.Horiz ((w.reed n).hi i) :=
  w.play.X _ (.inl ⟨_,rfl⟩)

lemma src (n i) : d.Horiz ((w.reed n).src i) :=
  w.play.X _ (.inr ⟨_,rfl⟩)

lemma near_split {x} (s : (C.axis .u).Splits x) (n i) :
    ((w.reed n).near i).Splits x :=
  (sup_comm ..).trans ((w.axis _).splits w.hq s _)

lemma far_split {x} (s : C.F.Splits x) (n i) :
    ((w.reed n).far i).Splits x := by
  have e := w.col.splits w.hq s (-key n i)
  rw [w.sound.F_pole,neg_neg] at e
  exact e

lemma face_no (n i) : Face C.F ((w.reed n).far i).no := by
  refine .inr ⟨key n i,?_⟩
  rw [w.sound.F_pole]
  rfl

lemma face_yes (n i) : Face C.F ((w.reed n).far i).yes := .inl ⟨_,rfl⟩

lemma fixed {A} {x : d.F.Single} (hx : d.Horiz x) (u : (C.axis .u).Splits x)
    (f : C.F.Splits x) : Glides w.cmd A x x :=
  Glides.horiz_fixed hx (fun n => Reed.fixed _ (fun _ => w.near_split u n _)
    (fun _ => w.far_split f n _) _)

variable {A : Zone t} (b : Bout d A)

abbrev remote (n : ℕ) := Reed.copyOne (w.reed n) b.ctrl

lemma nearby {x} (h : (C.axis .u).Splits (d.sf x)) (n i) :
    ((w.remote b n).near i).Splits (b.zone x) :=
  b.here ((w.reed _).near _) (w.src ..) (w.hi ..) (w.near_split h ..)

lemma faraway {x y} (h : IsCompl x y)
    (e : ∀ p i, A p i → ∀ z, Face C.F z → d.Switch p i x y z) (n i) :
    ((w.remote b n).far i).Splits (b.zone x) :=
  b.vs ((w.reed _).far _) h (fun _ _ ha => e _ _ ha _ (w.face_yes ..))
    (fun _ _ ha => e _ _ ha _ (w.face_no ..))

lemma quiet {x y} (u : (C.axis .u).Splits (d.sf x)) (h : IsCompl x y)
    (e : ∀ p i, A p i → ∀ z, Face C.F z → d.Switch p i x y z) :
    Sways w.cmd A x x :=
  Sways.exact_eq (fun n _ => Reed.fixed _ (w.nearby _ u n) (w.faraway _ h e n) _)

end Whistle
end Chamber

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
