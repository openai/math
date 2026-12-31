module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Extraction
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Install

/-!
# The first song from Harvest
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Tune.Harvest

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] [Nontrivial R]
  {Q : Quest t R} {a : Tune Q} (h : a.Harvest)

abbrev song : Song Q where
  A := h.B
  k := h.table
  symm := h.symm
  small := h.small

open scoped Classical in
def g (x : Q.Row) : h.B :=
  if hx : x ∈ h.B then ⟨x,hx⟩ else
    ⟨_,h.here _ (h.split.hit h.live).choose_spec⟩

def crowd := a.audience.map h.g

lemma exact_atom (x : h.B) :
    h.cut ⊓ h.crowd.atom x = h.cut ⊓ a.audience.atom x := by
  refine le_antisymm (h.split.cell_test (fun y e => ?_)) (inf_le_inf le_rfl
    (a.audience.atom_le (show h.g x = x by rw [g,dite_eq_left x.2])) )
  by_cases n : h.cut ⊓ a.audience.atom y = ⊥
  · rw [n]; exact bot_le
  change h.g y = x at e
  subst x
  rw [g,dite_eq_left (h.here y n)]

open Zoom
open Filter hiding map_sup map_inf map_top map_bot

lemma plays : h.song.Plays a.c.W := by
  obtain ⟨x,f⟩ := a.hall.flatStrong (x:=h.cut) h.horiz
  have m : Modest h.cut.val := (weighs_rk _ h.cut).modest
  obtain ⟨b,⟨i⟩⟩ := Tour.install (b:=⟨a.d⟩) a.zoom a.world h.cut.val m
    (fun e => h.live (Subtype.ext e)) ⟨x,f.symm⟩
  change Install b a.scene h.cut.val at i
  have sp : h.crowd.Splits h.cut := h.split.map _
  have pul := i.pull (s:=h.song) (fun c => (h.cut ⊓ h.crowd.cell c).val)
    (fun _ => inf_le_left) (by rw [map_top,inf_top_eq]) (by rw [map_bot,inf_bot_eq];rfl)
    (fun u v => congrArg Subtype.val (sp.distrib u v))
    (by
      intro u v
      rw [map_inf]
      exact congrArg Subtype.val ((inf_inf_inf_comm h.cut _ h.cut _).trans (by rw [inf_idem])).symm)
  refine ⟨b,?_⟩
  refine Exists.imp (fun _ h => h.1) (pul ?_ ?_)
  · intro p j B C
    let u (k : ℤ) := a.hall.read p k
    let l k := h.crowd.push (u k).toBoundedLatticeHom
    have c : (l 0).Comm (l j) := fun _ _ => a.dial_comm p 0 j _ _
    let z := u j (h.cut ⊓ h.crowd.cell C)
    have eq : z ⊓ u 0 (h.cut ⊓ h.crowd.cell B) ⊔ z ⊓ u 0 (h.cut ⊓ h.crowd.cell Bᶜ) = z := by
      simp only [z,u,map_inf]
      rw [a.hall.flat_read h.horiz p j]
      exact c.meet_split (sp.push _) B C
    exact congrArg Subtype.val eq
  · intro p j B C n
    have m : a.hall.read p 0 (h.cut ⊓ a.audience.atom B) ⊓
        a.hall.read p j (h.cut ⊓ a.audience.atom C) ≠ ⊥ := by
      rw [← h.exact_atom, ← h.exact_atom]
      exact fun e => n (congrArg Subtype.val e)
    have l : ∃ᶠ k in late, ∃ u, Q.c (p k) j = u :=
      (Eventually.of_forall fun k => ⟨_,rfl⟩).frequently
    obtain ⟨u,f⟩ := frequently_exists.mp l
    have e := Ultrafilter.frequently_iff_eventually.mp f
    exact e.mono fun k k' => k'.trans (h.read B C p j u e m).symm

end Tune.Harvest

lemma Quest.song {t : Terrain} {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    (Q : Quest t R) :
    ∃ W, Q.campus W ∧ ∃ s : Song Q, s.Sharp W := by
  obtain ⟨a⟩ := Q.tune
  obtain ⟨h⟩ := a.harvest
  exact ⟨_,a.c.live,h.song.sharp_exists a.world h.plays⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
