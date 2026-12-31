module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bracket

/-!
Eligibility by reflection
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall
open Filter

variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v}



open scoped Topology

section

variable {t : Turret} {s : Station I} {D : Type}

private lemma lower {p : I → Prop} (h : ∀ᶠ i in (t.station s).U.f, p i.2) :
    ∀ᶠ i in s.U.f, p i :=
  ((UFrame.eventually_prod _).mp h).exists.choose_spec

theorem reflect (q : Batch B.N) (e : Entry (t.Year I) D)
    (z : I → Col → ℚ) (hz : e.year = z ∘ Prod.snd)
    (white : s.F.White e.width)
    (pad : 0 ≤ s.pad)
    (h : ∃ m, Marked (t.station s) m
      (M := t.machine B) ⟨t.parcel B q, e⟩) :
    Swarm s e.width q ∧ ∃ m, Badge s q m := by
  obtain ⟨m,h⟩ := h
  have a : Approaches (t.station s).U s.F (z ∘ Prod.snd) e.width :=
    hz ▸ (show Approaches (t.station s).U s.F e.year e.width from h.approaches)
  have near : Near s z e.width := by
    refine ⟨a.supports, lower a.current, lower a.le, fun c ε he => ?_⟩
    apply lower (s := s) (t := t)
    have h' : e.width c < e.width c + s.pad + ε := by
      exact (le_add_of_nonneg_right pad).trans_lt (lt_add_of_pos_right _ he)
    exact (tendsto_pi_nhds.mp a.tendsto c).eventually (ge_mem_nhds h')
  obtain ⟨c,k⟩ := h.mass
  obtain ⟨j,b⟩ := ((UFrame.eventually_prod _).mp (h.badge.and k)).exists
  refine ⟨⟨⟨⟨z,near,?_⟩, ?_, ?_⟩, white, ⟨c,?_⟩⟩, m ∘ Prod.mk j, b.mono (fun _ g => g.1)⟩
  · apply lower (s := s) (t := t)
    filter_upwards [h.term] with i hi
    intro l
    change _ ∧ _ = (z ∘ Prod.snd) i
    rw [← hz]
    exact hi l
  · obtain ⟨_,g⟩ := (Turret.allowed_out h.allowed).exists
    exact g
  · obtain ⟨_,g⟩ := (Turret.buffered_out h.regular.spare).exists
    exact g
  · filter_upwards [b] with i hi
    refine ⟨fun _ => m (j,i), fun l => ⟨hi.1.1 l, hi.1.2.1.1, hi.1.2.2⟩, ?_⟩
    rw [← Finset.sum_mul]
    exact hi.2

end


namespace Bracket

lemma live_of_margins (fits : p.Fits) {h : ℚ} (a : Bracket x y)
    (l : Margin x ((p.C + 1)*h) a.left) (r : Margin y ((p.C + 1)*h) a.right)
    (j : Window h) :
    v.head.Live (tag p a j) := by
  unfold PIT.Heading.Live
  rw [width_tag]
  refine fits.saddle.live (a := Sway.const v.U j) ?_ (fits.saddle.reserve ?_ ?_) l r
  · simpa using j.prop.1
  · simpa using j.prop.1
  · simpa using j.prop.2

lemma open_of_lit {h : ℚ} (a : Bracket x y)
    (l : Margin x ((p.C + 1)*h) a.left) (r : Margin y ((p.C + 1)*h) a.right)
    (single : a.left.yaw = 0 ∨ a.right.yaw = 0)
    (pad : 0 ≤ v.wharf.st.pad)
    (valid : v.head.Valid v.wharf.st.F)
    {j : ℚ} (k : Lit (v.turret.station v.wharf.st) v.head (upper p a j)) :
    Open p h a := by
  have u := reflect _ (tag p a j) (a.left.year + a.right.year)
    (congrArg (· + _) (zero_add _)) (valid.bright k.2).1 pad k.1
  rw [width_tag] at u
  have z := (reflect (s := {v.wharf.st with pad := 0}) _ (tag p a j) (a.left.year + a.right.year)
    (congrArg (· + _) (zero_add _)) (valid.bright k.2).1 le_rfl k.1).1
  rw [width_tag] at z
  exact ⟨u.1,u.2,z,single,l,r⟩

end Bracket
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
