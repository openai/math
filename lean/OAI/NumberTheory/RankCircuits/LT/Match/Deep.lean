module
public import OAI.NumberTheory.RankCircuits.LT.Match.Clef
public import OAI.NumberTheory.RankCircuits.LT.Whit.Lyric
import OAI.NumberTheory.RankCircuits.LT.Base.Dial

/-! Passing to a common deep level. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {S : Set Nat.Primes} {t : Flight F E}

variable {a : Tones E}

theorem deep [PadLaw] [Lyric] (dome : Dome E 1) (h : t.Summit S a)
    {s : Finset (Line F S)} (hs : ∀ l ∈ s, Lands t S a l) :
    ∃ p : Setup t S, Peak p a ∧ ∀ l ∈ s, ∃ f, p.down.Clef l f := by
  obtain ⟨q,hq,v,ns⟩ := h.escape
  obtain ⟨w,rfl⟩ := Spot.under_surjective t.i v
  obtain ⟨C,c⟩ := Cap.exists_cap dome
  obtain ⟨W,V,hw,hv,e,r⟩ := PadLaw.paired t h.guided S h.cofin
  let P (n : ℕ) : Setup t S :=
    { freq := fun j => a _ j.v
      esc := ⟨q,hq,w⟩
      dark := ns
      good := h.good _
      cofin := h.cofin
      C := C
      cap := c
      carried := c.down (t.NAU_dial 1)
      W := W n
      V := V n
      padUp := hw.pad n
      padDown := hv.pad n
      padMatch := e n }
  have high : ∀ᶠ n in atTop, Peak (P n) a := by
    filter_upwards [Lyric.attune h.good h.occurs hw] with n hn
    exact ⟨h,fun _ => rfl,hn,r n⟩
  have low : ∀ᶠ n in atTop, ∀ l ∈ s, ∃ f, (P n).down.Clef l f := by
    apply (eventually_all_finset s).mpr
    intro l hl
    obtain ⟨ω,b,d,rfl⟩ := hs l hl
    filter_upwards [high,Lyric.attune (fun r hr => (h.good r hr).under t.i) d.occurs hv]
      with n hn he
    exact hn.claim d he
  obtain ⟨n,hn⟩ := (high.and low).exists
  exact ⟨P n,hn⟩

namespace Peak
variable [Lyric] {p : Setup t S} (h : Peak p a)
include h

lemma prop {l k f g} (c : p.up.Clef l f) (d : p.up.Clef k g) :
    ∃ z : ℂ, f = z • g :=
  Lyric.thin h.summit.good h.summit.ac p.padUp (h.top_sing c) c.pad
    (h.top_sing d) d.pad d.ne

lemma fixed {l f} (c : p.up.Clef l f) :
    ∀ g, f (p.up.spin g) = f g :=
  Lyric.fixed h.summit.good h.summit.ac p.padUp (h.top_sing c) c.pad
    _ h.summit.stable h.stable

end Peak

def Count (p : Setup t S) : Prop :=
  (∃ l f, p.down.Clef l f) ∧
  ∀ s : Finset (Line F S), (∀ l ∈ s, ∃ f, p.down.Clef l f) → s.card ≤ t.d

theorem bundle_of [PadLaw] [Lyric] (dome : Dome E 1) (h : t.Summit S a)
    (count : ∀ p : Setup t S, Peak p a → Count p) : Bundle t S a where
  descend := by
    obtain ⟨p,hp,-⟩ := deep dome h (s:=∅) (by simp)
    obtain ⟨_,_,c⟩ := (count p hp).1
    obtain ⟨_,_,d,-⟩ := hp.lands c
    exact ⟨_,_,d⟩
  small s hs := by
    obtain ⟨p,hp,k⟩ := deep dome h hs
    exact (count p hp).2 s k

end OAI.NumberTheory.RankCircuits.LT.Match
