module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heating.Bars

/-!
HX maps give tower maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC.Heating
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {H : HX G κ} [H.Rolls]
variable {X Y Z : H.Obj} {B : G.R} {D : Stage} {M : D.Motion}
variable {a b c d : ℝ}

namespace Vessel

variable (P : Vessel H B M) (h : Bar B X) (k : Bar B Y) (l : Bar B Z)

def Matches (f : X ⟶ₕ Y) (g : P.tower h ⟶ₜ P.tower k) : Prop :=
  ∀ {a b z x}, P.Near h a b z x → P.Near k a b (g z) (f x)

theorem has_match (f : X ⟶ₕ Y) : ∃ g, P.Matches h k f g := by
  have step (a b) : ∃ g : (P.tower h).bar a b ⟶ₒ (P.tower k).bar a b,
      ∀ x, g (P.atBand h a b x) = P.atBand k a b (f x) := by
    obtain ⟨g, hg, e⟩ := P.slide h k f 0 (add_zero a).ge (add_zero b).ge
    exact ⟨⟨_, M.zero.mp hg⟩, fun x => by simpa [St.cast_zero] using! e x⟩
  choose g e using step
  obtain ⟨g', hg', ee⟩ := (P.tower h).liftHom (P.tower k) g (by
    intro s a b c d ha hb x
    obtain ⟨x, rfl⟩ := P.at_surj h a b x
    rw [e]
    simp only [tower, Tower.Bars.tower_shift]
    change g _ _ (P.shift h s ha hb _) = P.shift k s ha hb _
    rw [shift_at, shift_at, e, Hom.apply_roll])

  refine ⟨g', fun {a b z x} hx => ⟨hg' a hx.mem, ?_⟩⟩
  exact (ee a b ⟨z, hx.mem⟩).symm.trans (by rw [hx.choose_spec, e])

def map (f : X ⟶ₕ Y) : P.tower h ⟶ₜ P.tower k :=
  (P.has_match h k f).choose

theorem near_map (f) : P.Matches h k f (P.map h k f) :=
  (P.has_match h k f).choose_spec

theorem map_eq {f g} (hg : P.Matches h k f g) : P.map h k f = g := by
  ext z
  obtain ⟨a, ha⟩ := (P.tower h).cover z
  refine sub_eq_zero.mp ((P.tower k).sep _ (fun b => ?_))
  obtain ⟨x, hx⟩ := P.near_of_mem h ha b
  exact (P.near_map h k f hx).close (hg hx)

theorem map_id : P.map h h (Hom.id X) = (P.tower h).id := by
  apply P.map_eq
  intro a b z x hx
  simpa using hx

theorem map_add (f g) : P.map h k (f + g) = P.map h k f + P.map h k g := by
  apply P.map_eq
  intro a b z x hx
  simpa using (P.near_map h k f hx).add (P.near_map h k g hx)

theorem map_comp (g f) :
    P.map h l (Hom.comp g f) = (P.map k l g).comp (P.map h k f) := by
  apply P.map_eq
  intro a b z x hx
  simpa using P.near_map k l g (P.near_map h k f hx)

end OAI.NumberTheory.ShaFiniteness.RC.Heating.Vessel
