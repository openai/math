module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Duet
public import OAI.NumberTheory.Langlands.Cyc.CycloBase
import OAI.NumberTheory.Langlands.Witt.FrameZPow

/-! Canonical packet and leg tags at disk arguments. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

open Tori Filter

variable {p : Nat.Primes}

open Classical in
def note (z : Cyc.K p) : StringTag p where
  α := if Cyc.Good z then Cyc.B z else p.val
  deep := by
    by_cases h : Cyc.Good z
    · rw [ite_eq_left h]
      exact ⟨_, h.vpos, h.tall⟩
    · rw [ite_eq_right h]
      exact (Coil.pTag p).deep

lemma note_eq {z : Cyc.K p} (h : Cyc.Disk z) : (note z).α = Cyc.B z := by
  rw [note]
  dsimp only
  split
  · rfl
  · rename_i hn
    have : z = 0 := by_contra fun hz => hn ⟨h,hz⟩
    rw [this, Cyc.B_zero]

def octave (k : ℤ) (t : StringTag p) : StringTag p where
  α := (Witt.frob ^ k) t.α
  deep := by
    obtain ⟨s,hs,h⟩ := t.deep
    have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
    refine ⟨(p.val : ℝ)^k*s, by positivity, ?_⟩
    unfold Tags.integralDepth
    rw [mul_div_assoc, ←map_natCast (Witt.frob ^ k), ←map_sub, Witt.frob_zpow_mem_bracket]
    exact h

lemma octave_z (k : ℤ) (t : StringTag p) : (octave k t).z = (FF ^ k) t.z := by
  rw [FF_ft]
  ext
  change _ = (Witt.Frame.frob ^ k) t.z.val
  rw [Tag.z_val, Tag.z_val, Witt.Frame.frob_zpow_algebraMap]
  rfl

lemma pale_tag {t : StringTag p} {s}
    (h : t.α - p.val ∈ Cyc.ideal p s) :
    pale (s / Digit.logP p) t.z := by
  apply trim_iff.mpr
  rw [Tag.z_val, pu_val, ←map_natCast (algebraMap (AinfC p) _), ←map_sub,
    Witt.Frame.algebraMap_mem_ideal]
  exact h

lemma chord_tag {d} {t u : StringTag p} (w : (AinfC p)ˣ)
    (h : t.α - w.val * u.α ∈ Cyc.ideal p d) :
    chord d t.z u.z := by
  apply chord.of_unit w
  rw [Tag.z_val, Tag.z_val, ←map_mul, mul_comm u.α, ←map_sub,
    Fr.ideal, Witt.Frame.algebraMap_mem_ideal]
  exact h

lemma chord_associated {t u : StringTag p} (h : Associated t.α u.α) (d) :
    chord d t.z u.z := by
  obtain ⟨w,hw⟩ := h.symm
  apply chord_tag w
  rw [mul_comm, hw, sub_self]
  exact zero_mem _

lemma chord_note {d} {x y : Cyc.K p} (h : Cyc.Contact d x y)
    (hx : Cyc.Disk x) (hy : Cyc.Disk y) :
    chord d (note x).z (note y).z := by
  obtain ⟨w,hw⟩ := h
  apply chord_tag w
  rw [note_eq hx, note_eq hy]
  exact hw

lemma chord_base (p : Nat.Primes) (n k : ℤ) (d) :
    chord d (octave k (note (Cyc.base p n))).z (β p (k+n)) := by
  rw [β, ← FF_ft, ← octave_z]
  apply chord_associated
  change Associated ((Witt.frob ^ k) _) ((Witt.frob ^ (k+n)) _)
  rw [note_eq (Cyc.good_base _ _).disk, zpow_add]
  exact (Cyc.B_base_assoc p n).map (Witt.frob ^ k)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {J : Type} (L : S.Ledger J) (T : l.Stop J)

lemma soft_tags (t : S.Leg → StringTag p) : Soft (fun i => (t i).z) := by
  have he : ∀ i, ∀ᶠ e in nhdsWithin 0 (Set.Ioi 0), pale e (t i).z := by
    intro i
    obtain ⟨d,hd,h⟩ := (t i).deep
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds (div_pos hd (Digit.logP_pos p)))] with e he
    exact trim_antitone he (pale_tag h)
  exact (eventually_mem_nhdsWithin.and (eventually_all.mpr he)).exists

def dynamic (r : J → Cyc.K p) (i : S.Leg) :=
  octave (T.k i) (L.assign (Coil.beta p) (note ∘ r) i)

def voice (r : J → Cyc.K p) (i : S.Leg) := (L.dynamic T r i).z

lemma soft_voice (r) : Soft (L.voice T r) := soft_tags _

lemma equation_dynamic {r} (hr : ∀ j, Cyc.Disk (r j)) (i) :
    L.equation T r i = (L.dynamic T r i).α := by
  rw [equation, dynamic, octave]
  unfold assign
  cases L.packet i
  · rfl
  · simp [note_eq (hr _)]

variable {L T}

lemma Call.chord {r} {q : l.Quake} {x} (hc : L.Call T r q x)
    (hr : ∀ j, Cyc.Disk (r j)) (d i) :
    chord d (L.voice T r i) (q.z i) :=
  chord_associated (by rw [← equation_dynamic _ _ hr]; exact (hc.tags i).symm) _

lemma assign_rel {α δ : Type} (r : α → δ → Prop)
    {x y f g} (h : r x y) (hh : ∀ j, r (f j) (g j)) (i) :
    r (L.assign x f i) (L.assign y g i) := by
  unfold assign
  cases L.packet i with
  | none => exact h
  | some j => exact hh j

lemma oct_chord {d} (k : ℤ) (x y : StringTag p) (h : chord d x.z y.z) :
    chord ((p.val : ℝ) ^ k * d) (octave k x).z (octave k y).z := by
  rw [octave_z, octave_z]
  exact h.ff k

lemma voice_contact {d r r'}
    (hr : ∀ j, Cyc.Disk (r j)) (hr' : ∀ j, Cyc.Disk (r' j))
    (hc : ∀ j, Cyc.Contact d (r j) (r' j)) (i) :
    chord ((p.val : ℝ) ^ T.k i * d) (L.voice T r i) (L.voice T r' i) := by
  unfold voice dynamic
  apply oct_chord
  exact assign_rel (fun x y : StringTag p => chord d x.z y.z) (chord.refl _)
    (fun j => chord_note (hc j) (hr j) (hr' j)) i

lemma voice_base (n : J → ℤ) (i d) :
    chord d (L.voice T (fun j => Cyc.base p (n j)) i) (β p (T.k i + L.assign 0 n i)) := by
  unfold voice dynamic assign
  cases L.packet i
  · simp only [Option.map_none, Option.getD_none, add_zero, octave_z, β, FF_ft]
    exact chord.refl _
  · exact chord_base p _ _ d

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
