module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Players
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Chamber.Whistle.Duet
import OAI.NumberTheory.Langlands.Biscore.BiscoreTensor

/-!
# Composing the shear
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Chamber.Whistle

variable {t : Terrain} {R : Type} [CommRing R] {k : ℕ} {d : Desk t}

variable [Finite R] [Nontrivial R] {e j : Desk t}
  {f : d.Push j} {g : e.Push j} (F : Desk.Fusion f g)
  {C : Chamber R k d.F.Single} {c : Nat.Primes → ℤ → R} {r q : ℝ}
  (w : Whistle j (C.push f.fone) c r q)
  {A : Zone t}
include F

lemma hush {y} (flat : e.Horiz y) :
    Glides w.cmd A (g.f y) (g.f y) :=
  w.fixed (g.horiz flat)
    ((C.axis .u).splits_leftHom F.music y)
    (C.F.splits_leftHom F.music y)

lemma hush_key {P} (s : StrongKey e P) (l) :
    Glides w.cmd A (g.f (P.pos.ge l)) (g.f (P.pos.ge l)) := by
  obtain ⟨B,rfl⟩ := s.lift
  refine ⟨_,_,(g.f_sf _).symm,(g.f_sf _).symm,?_⟩
  refine w.quiet ?_ ((B.isCompl l).map (g.s.hom _).toBoundedLatticeHom) ?_
  · rw [← g.f_sf]
    exact (C.axis .u).splits_leftHom F.music _
  · intro _ _ _ _ hz
    obtain ⟨x,_,rfl⟩ := (show Face (C.F.push f.fone) _ from hz).push
    exact F.right.switch _ _ (B.isCompl l) x

lemma hush_trial {y : Blade R k e} {l q' o} (h : Blade.Sharp y c r l q' o) (p u v) :
    Glides w.cmd A (g.f (y.trial q' p u v)) (g.f (y.trial q' p u v)) := by
  rw [Blade.trial, test]
  change Glides _ _ (g.fone _) (g.fone _)
  rw [map_inf,map_inf,g.fone.map_iInf]
  exact .inf (w.hush F (h.offset _))
    (.inf (w.hush F (h.play.pivot ..))
      (.iInf fun _ => w.hush_key F (h.play.D _ _ _) _))

end Chamber.Whistle

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] [Nontrivial R] {Q : Quest t R}
  (a : Tune Q)

open Chamber

variable (i : ℕ) (v : Q.Row)

lemma individual (p : a.Player) :
    ∃ g, (∀ u w, Glides g (sectionOf Q.c u) (a.trial i p w) (a.trial i p (w + u • v))) ∧
      ∀ j, p ≠ j → ∀ u w, Glides g (sectionOf Q.c u) (a.trial i j w) (a.trial i j w) := by
  let f := a.gate i p
  obtain ⟨B,s,b,r,h,k⟩ := (a.native_sharp i p).snap _ (a.work_live (a.row_work v))
  have l := a.sharp i p
  have W : Whistle (a.d i).toDesk ((a.native i p).C.push f.fone) Q.c Q.r (a.unit i p) :=
    ⟨a.unit_pos ..,l.sound,l.play⟩
  have W' : Whistle _ (B.push f.fone) Q.c Q.r (a.unit i p) :=
    ⟨a.unit_pos ..,b.push _,r.push f⟩
  refine ⟨W.duet W',fun u w => ?_, fun j ne u w => ?_⟩
  · unfold trial Blade.trial
    rw [map_add,map_smul]
    refine Glides.inf ?_ (W.turn_test W' (s.push f) ..)
    have le : block {.u} ≤ block (active a.c.l) (R:=R) := block_mono (by simp [active])
    exact (W'.fixed (l.offset _) ((k.push f.fone).1 _) ((h.push f.fone).1 _)).trans
      (W.fixed (l.offset _) ((l.X le).1 _) (l.F.1 _)).symm
  · rw [trial_gate]
    have F := a.apart i ne
    have sharp := a.native_sharp i j
    exact (W'.hush_trial F sharp _ _ _).trans (W.hush_trial F sharp _ _ _).symm

lemma group_shear :
    ∃ g, ∀ u w, Glides g (sectionOf Q.c u) (a.pass i w) (a.pass i (w + u • v)) := by
  classical
  let := Fintype.ofFinite a.Player
  suffices h : ∀ s : Finset a.Player, ∃ g, ∀ p u w,
      Glides g (sectionOf Q.c u) (a.trial i p w)
        (a.trial i p (if p ∈ s then w + u • v else w)) by
    obtain ⟨g,e⟩ := h Finset.univ
    exact ⟨g,fun u w => Glides.iInf fun p => by simpa using e p u w⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.id, fun p u w => ?_⟩
    rw [ite_eq_right (Finset.notMem_empty p)]
    exact .id (a.trial_strong ..)
  | insert p s hn ih =>
    obtain ⟨g,e⟩ := ih
    obtain ⟨h,own,away⟩ := a.individual i v p
    refine ⟨g.trans h,fun j u w => (e j u w).trans ?_⟩
    rcases eq_or_ne j p with rfl|ne
    · simpa [hn] using own u w
    · simp only [Finset.mem_insert,ne,false_or]
      exact away _ ne.symm u _

def cmd := (a.group_shear i v).choose

lemma shift (u w) :
    Glides (a.cmd i v) (sectionOf Q.c u) (a.pass i w) (a.pass i (w+u • v)) :=
  (a.group_shear i v).choose_spec ..

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
