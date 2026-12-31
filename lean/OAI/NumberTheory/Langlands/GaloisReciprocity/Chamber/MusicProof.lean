module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Music
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Spectrum
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Couple
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.ConsoleOps
import OAI.Analysis.Langlands.Growth.Tactic

/-! # Pay the palette costs, play the readings -/
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch Filter Real
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} {U : UFrame I}

namespace Channel

open Analysis.Langlands

variable {X A B : I → Type} [∀ i, Nonempty (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    (c : Channel) (s : Frame U)

lemma palette {n : I → ℕ}
    (h : Moderate (c.focus s).T (U.cls fun i => (n i : ℝ))) :
    ∀ᶠ i in U.f, log (n i) ≤ c.cost (s i) := by
  cases c <;> simp only [focus,far] at h <;> simp only [cost] <;>
    growth [s.huge,h]

lemma copies {f : ∀ i, X i → A i} {g : ∀ i, X i → B i}
    (h : ∀ᶠ z in (c.focus s).same X, delta U z f = 0 ↔ delta U z g = 0) :
    ∀ᶠ i in U.f, Copies (c.cost (s i)) (f i) (g i) := by
  obtain ⟨p,hp⟩ := h
  have hl : ∀ᶠ i in U.f, ∀ x y, p.mark i x = p.mark i y →
      (f i x = f i y ↔ g i x = g i y) := by
    refine U.eventually_forall.mpr fun x => U.eventually_forall.mpr fun y =>
      Ultrafilter.eventually_imp.mpr fun hxy => ?_
    have hh := hp (fun i => (x i,y i)) hxy
    change delta U (fun i => (x i,y i)) f = 0 ↔ delta U (fun i => (x i,y i)) g = 0 at hh
    rw [delta_zero,delta_zero] at hh
    exact ((Ultrafilter.eventually_imp.mpr hh.mp).and
      (Ultrafilter.eventually_imp.mpr hh.mpr)).mono fun _ h => ⟨h.1,h.2⟩
  filter_upwards [c.palette s p.cost,hl] with i h k
  exact ⟨p.Color i,inferInstance,p.mark i,h,k⟩

lemma few {f : ∀ i, X i → A i}
    (h : ∀ᶠ z in (c.focus s).same X, delta U z f = 0) :
    ∀ᶠ i in U.f, Few (c.cost (s i)) (f i) := by
  have he : ∀ᶠ i in U.f, Copies (c.cost (s i)) (f i) (fun _ => (0 : ℤ)) := by
    apply c.copies
    filter_upwards [h] with z hz
    exact iff_of_true hz ((delta_zero ..).mpr (Eventually.of_forall fun _ => rfl))
  filter_upwards [he] with i hi
  obtain ⟨C,hf,mark,hc,hm⟩ := hi
  exact ⟨C,hf,mark,hc,fun x y h => (hm x y h).mpr rfl⟩

end Channel

namespace Modem
open Channel

variable {m : Modem E} {s : Frame U} {k : m.Fleet s}
    (h : m.Works k)
include h

variable (J : Type) [Fintype J]

lemma Works.chorusRows (c : Channel) :
    ∀ᶠ i in U.f, ∀ (x : J → m.θ.Local) (α : m.Note) (β : J → m.Note),
      m.Rhyme (s i) c x α β →
      Few (c.cost (s i)) (fun y =>
        (k i).row α y - ∑ j, m.lift (s i) (x j) * (k i).row (β j) y) := by
  refine U.eventually_forall.mpr fun x => U.eventually_forall.mpr fun α =>
    U.eventually_forall.mpr fun β => Ultrafilter.eventually_imp.mpr fun hm => ?_
  apply c.few
  exact (h.sharp c).row_mimic (k.mimic hm) (fun _ y => y)

lemma Works.chorus :
    ∀ᶠ i in U.f, m.Chorus (s i) J (k i) := by
  have col : ∀ᶠ i in U.f, ∀ (x : J → m.θ.Local) (α : m.Note) (β : J → m.Note),
      m.Rhyme (s i) .broad x α β →
      Few (broad.cost (s i)) (fun z =>
        (k i).col α z - ∑ j, (k i).col (β j) (m.lift (s i) (x j) * z)) := by
    refine U.eventually_forall.mpr fun x => U.eventually_forall.mpr fun α =>
      U.eventually_forall.mpr fun β => Ultrafilter.eventually_imp.mpr fun hm => ?_
    apply broad.few
    refine h.wide.col_mimic (k.mimic hm) (fun j => k.bounded ?_) (fun _ z => z)
    filter_upwards [hm] with i hi
    obtain ⟨_,_,_,_,hb,_⟩ := hi
    exact (hb j).encoded
  filter_upwards [col,h.chorusRows J .sharp,h.chorusRows J .broad] with i col s b
  refine ⟨?_,fun he => col _ _ _ he⟩
  rintro (_|_) x α β
  · exact s _ _ _
  · exact b _ _ _

lemma Works.coupled : ∀ᶠ i in U.f, m.Coupled (s i) (k i) (k i).stir := by
  have row : ∀ᶠ i in U.f, ∀ α, Audible (s i) α →
      Copies (broad.cost (s i))
        (fun t : (m.Mark (s i) × m.Circle (s i)) × m.Hidden (s i) =>
          t.1.1 + (k i).row α t.2)
        (fun t => ((k i).stir t.1).2 + m.woundRow (s i) α t.2) := by
    refine U.eventually_forall.mpr fun α => Ultrafilter.eventually_imp.mpr fun ha => ?_
    apply broad.copies
    exact h.wide.woundRow (X := fun i => (m.Mark (s i) × m.Circle (s i)) × m.Hidden (s i))
      (fun _ x => x.1.1) (fun _ x => x.1.2)
      (k.bounded ha) (fun _ x => x.2)
  have col : ∀ᶠ i in U.f, ∀ β, Audible (s i) β →
      Few (broad.cost (s i)) (fun t =>
        (k i).col β t.1 - m.woundCol (s i) β ((k i).stir t).2) := by
    refine U.eventually_forall.mpr fun β => Ultrafilter.eventually_imp.mpr fun hb => ?_
    apply broad.few
    exact h.wide.woundCol (X := fun i => m.Mark (s i) × m.Circle (s i))
      (fun _ x => x.1) (fun _ x => x.2) (k.bounded hb)
  exact (row.and col).mono fun _ h => ⟨h.1,h.2⟩

lemma Works.live : ∀ᶠ i in U.f, m.Live (s i) (k i) := by
  have cross : ∀ᶠ i in U.f, ∀ x α β,
      m.Tuned (s i) .broad x → m.Clap (s i) x α β →
      Few (broad.cost (s i)) (fun t : m.Hidden (s i) × m.Mark (s i) =>
        (k i).row α (t.1 + (k i).col β t.2) - ((k i).row α t.1 + m.lift (s i) x * t.2)) := by
    refine U.eventually_forall.mpr fun x => U.eventually_forall.mpr fun α =>
      U.eventually_forall.mpr fun β => Ultrafilter.eventually_imp.mpr fun hx =>
      Ultrafilter.eventually_imp.mpr fun hc => ?_
    apply broad.few
    refine h.wide.translate (α:=α) (β:=β) (X := fun i => m.Hidden (s i) × m.Mark (s i))
      (k.bounded ?_) (k.bounded ?_) (k.tone hx) ?_ (fun _ y => y.1) (fun _ z => z.2)
    · filter_upwards [hc] with i hi
      obtain ⟨_,_,ha,_⟩ := hi
      exact ha.encoded
    · filter_upwards [hc] with i hi
      obtain ⟨_,_,_,hb,_⟩ := hi
      exact hb.encoded
    · have he : ∀ᶠ i in U.f, |α i ⬝ᵥ β i - m.θ.real (x i)| ≤ exp (-((s i).M ^ 109)) := by
        filter_upwards [Fleet.clap_error m s,hc] with i hi hi'
        exact hi _ _ _ hi'
      refine Eq.mpr (congrArg (k.wire broad).Fine ?_) (k.fine broad he)
      unfold dotProduct Wire.vec Radiogram.real
      ultra with i
      rfl
  filter_upwards [h,h.coupled,cross,h.commute,Fleet.clap_error m s]
    with i hi hc cr co ce
  refine ⟨hi,⟨_,hc⟩,fun _ hx _ _ hh => cr _ _ _ hx hh,fun x hx α β hh => ?_⟩
  have he := ce _ _ _ hh
  rw [abs_sub_comm] at he
  obtain ⟨_,_,ha,hb,_⟩ := hh
  exact co α β x ha.encoded hb.encoded he hx

end Modem

public theorem music : Music where
  play m _ _ s := by
    obtain ⟨k,h⟩ := m.consoles s
    exact ⟨k,h.live,fun J _ => h.chorus J⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
