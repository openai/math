module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Roster
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Unhide

/-!
# Casting the sensors and staking at the negative
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Logic.Langlands.Pulse Real Stage

namespace Session

open Analysis.Langlands


variable [Scope] [Clock] [Scene] [Site] [Receiver] [Roster] [Packet]
open Scene Site Receiver Roster Packet

abbrev V [Tick] := packet.Word
abbrev Segment [Tick] := Fin packet.len
abbrev station [Tick] (i : Segment) := Q (packet.pick i)
abbrev shift [Tick] (v : V) : ℝ := u * packet.index v

lemma word_bits : Often (cash/2 ≤ bits V ∧ bits V ≤ cash) := word

lemma short : Moderate (glim k) (glim ↑packet.len) := by
  have h : Often (packet.len * (ε*T) ≤ bits V) :=
    lengths.imp fun h => packet.length_le (fun i => (h i).1)
  pace [h,word_bits,hk,hT,pos]

lemma crt : Often (∀ v : V, (packet.index v : ℝ) ≤ exp cash ∧
    ∀ i, (packet.index v : ZMod (packet.ℓ i)) = packet.coord i v) := by
  pulse [word_bits,sized_P] with g sz
  intro v
  obtain ⟨a,b⟩ := packet.index_spec sz.inj v
  exact ⟨a.trans (exp_le_exp.mpr g.2),b⟩

omit [Site] [Receiver] [Roster] [Packet] in
lemma u_small : Often (|u| ≤ exp (-10 * cash)) := by
  pulse [trial] with h
  rcases h.shift with g | ⟨g,_⟩
  · rwa [← mul_assoc (-10:ℝ) k T]
  · have := g 2
    norm_num at this

lemma negative : Often (Negative K F J 1 V shift) := by
  have l : Often (exp cash ≤ J * exp (-(K:ℝ)*F)) := by pace [hk,hT,logJ]
  have r : Often (J * |u| ≤ exp (-(K:ℝ)*F)) := by pace [u_small,hk,hT,logJ]
  have s : Often (bits V ≤ 2 * (1:ℕ) * log J) := by pace [word_bits,logJ,rich_cash]
  pulse [l,r,s,crt] with l r s c
  refine ⟨s,fun v _ => packet.index v, fun _ => u, fun v _ => ?_,fun _ => r,?_⟩
  · rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
    exact (c v).1.trans l
  · simp [shift]

lemma stake : ∃ a b, Stake M amp box shift a b := by
  have h : Limited (glim (amp^2 * ((M.r+1 : ℝ)*box.m + bits V))) := by
    pace [amp_scale,word_bits,hbox,rich_cash]
  obtain ⟨b,g⟩ := limited_iff.mp h
  refine ⟨1/16,b+1,?_,by norm_num,by positivity,?_,?_⟩
  · have h : Often (exp cash ≤ exp (2*k*T)) := by pace [hk,hT]
    pulse [trial,crt,h] with s c h
    exact fun v => s.contains _ ((c v).1.trans h)
  · change Often (1/16 ≤ amp^2 * bits V)
    unfold amp temp
    pace [word_bits,rich_cash,logJ]
  · change Often (amp^2 * ((M.r+1 : ℝ)*box.m + bits V) ≤ b+1)
    pace [g]

lemma sta (i : ∀ [Tick], Segment) : Station (station i) := q_station _
lemma clears (i : ∀ [Tick], Segment) : Clear (station i) := q_clear _

/-- Measurements allowed in the positive outer register. -/
def Tunes [Tick] (O : Alphabet) : Prop :=
  bits O ≤ exp F ∧
  ∀ (θ : ℝ), N * |θ| ≤ n * exp (-(K:ℝ) * F) →
  ∀ b, FitsBand F b → ∃ o : L.pane .high b → O → ℝ,
    L.Budget K F .high b (D.probe (n := n) θ b o)

class CastMembers where
  outer [Tick] : Alphabet
  tunes : Often (Tunes outer)
  hideSensor [Tick] : L.HideSensor n V
  hidden : Often (hideSensor.Good shift K F J)

lemma castMembers : Nonempty CastMembers := by
  let : Nonempty Alphabet := ⟨circle 1⟩
  have h : Often (∃ O, Tunes O) := sensor.imp fun g => g.probes
  obtain ⟨O,h⟩ := h.choose
  let [Tick] := hide_nonempty L n V
  obtain ⟨d,g⟩ := (((kit.and (deep_range n depth)).and negative).imp
    fun ⟨⟨t,r⟩,s⟩ => t.hide n J r.1 V shift s).choose
  exact ⟨⟨O,h,d,g⟩⟩

variable [CastMembers]
open CastMembers

/-- The packed arena. -/
def A [Tick] : Arena packet n :=
  ⟨outer, shift, hideSensor, steps, gain⟩

lemma awake : Often (A.Awake K F J) :=
  (world.valid.and CastMembers.hidden).imp fun ⟨w,h⟩ =>
    ⟨w.sound.toSlotLaw,w.climate,h,Nat.cast_nonneg _,gain_temp⟩

lemma disk : Often (bits A.Disk ≤ exp (2*F)) := by
  simp only [Arena.disk_bits]
  change Often (bits outer + steps * (log N + log P.m) ≤ exp (2*F))
  have m : Often (P.m ≤ 2*N) := sized_P.imp fun h => h.mn
  have o : Often (bits outer ≤ exp F) := tunes.imp fun h => h.1
  pace [o,bt,m,logNt,steps_mod]

def scan [Tick] (i : Segment) (b : Band) : A.Scan b :=
  { θ := theta (station i)
    offset := Classical.epsilon fun o =>
      L.Budget K F .high b (D.probe (n := n) (theta (station i)) b o) }

lemma scan_ok (i : ∀ [Tick], Segment) {b : ∀ [Tick], Band} (hb : FieldOK b) :
    Often (L.Budget K F .high b (D.probe (n := n) (scan i b).θ b (scan i b).offset)) := by
  have t : Often (|theta (station i)| ≤ θcap) := (sta i).sound.imp fun g => g.cap
  have h : Often (N * |theta (station i)| ≤ n * exp (-(K:ℝ) * F)) := by
    pace [t,hT,depth,logNt]
  pulse [tunes,h,hb.fits] with t p f
  exact Classical.epsilon_spec (t.2 _ p b f)

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
