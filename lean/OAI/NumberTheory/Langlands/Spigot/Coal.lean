module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rotor
public import OAI.NumberTheory.Langlands.Spigot
import OAI.NumberTheory.Langlands.Spigot.SpigotMap
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Transporting heat on padded carriers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Spigot

open scoped Ac

open LatticeModifications RotorSet

variable {N : Ac.{0}} [Tensor N] {Y : N}

private lemma Tower.exchange {root top new : Spigot Y} {n p}
    (t : Tower root (n+1) top p)
    {e : Mor new.carrier top.carrier} (he : e.IsIso)
    (hm : Carries e new.val top.val) :
    Tower root (n+1) new (e ≫ₐ p) := by
  cases t with
  | @fork _ child _ π _ q t split l r =>
    refine .fork (q := e ≫ₐ q) t ?_ ?_ ?_
    · rw [← bip.seq_lift]
      exact he.seq split
    · rw [wl_seq, ← Mor.seq_assoc, ← hm, Mor.seq_assoc, l, Mor.seq_add]
      simp only [Mor.seq_assoc]
    · rw [wl_seq, ← Mor.seq_assoc, ← hm, Mor.seq_assoc, r, Mor.seq_assoc]

theorem Hot.via {a b : Spigot Y} (h : a.Hot)
    {e : Mor b.carrier a.carrier} (he : e.IsIso)
    (hm : Carries e b.val a.val) : b.Hot := by
  obtain ⟨u,rfl,t⟩ := h
  let v : ℕ → Spigot Y
    | 0 => b
    | n+1 => u (n+1)
  refine ⟨v,rfl,?_⟩
  intro i
  cases i with
  | zero =>
    obtain ⟨p,hp⟩ := t 0
    exact ⟨_,hp.exchange he hm⟩
  | succ n => exact t _

theorem Hot.send {a b : Spigot Y} (h : a.Hot)
    {e : Mor a.carrier b.carrier} (he : e.IsIso)
    (hm : Carries e a.val b.val) : b.Hot := by
  refine h.via he.iso.inv_isIso (hm.cancel he ?_)
  change Carries (he.iso.hom ≫ₐ he.iso.inv) _ _
  simpa using carries_aid a.val

private abbrev blanket (v : Spigot Y) (Z : N) : Spigot Y :=
  ⟨_, pad v.val Z⟩

private def swap (X Y Z : N) : IsoA ((X ⊗ₒ Y) ⊗ₒ Z) ((X ⊗ₒ Z) ⊗ₒ Y) :=
  (tAssoc ..).trans (((IsoA.refl X).tensor (tBraid ..)).trans (tAssoc ..).symm)

private lemma Tower.blanketed {root top : Spigot Y} {n p} (t : Tower root n top p)
    (Z : N) : Tower (blanket root Z) n (blanket top Z) (p ▷ₐ Z) := by
  induction t with
  | leaf =>
    rw [show aid root.carrier ▷ₐ Z = aid (root.carrier ⊗ₒ Z) by strings]
    exact .leaf
  | @fork _ child top π p q t split l r ih =>
    let s := swap child.carrier Y Z
    refine .fork (q := q ▷ₐ Z ≫ₐ s.hom) ih ?_ ?_ ?_
    · exact split_seq (split_map (tRight Z) split) s.hom_isIso
    · change pad top.val Z ≫ₐ _ = (_ ≫ₐ pad root.val Z) + _
      calc
        _ = (top.val ≫ₐ Y ◁ₐ p) ▷ₐ Z ≫ₐ (tAssoc ..).hom := by
          unfold pad
          strings
        _ = _ := by
          have add {X Y : N} (f g : Mor X Y) :
              (f+g) ▷ₐ Z = f ▷ₐ Z + g ▷ₐ Z := (tRight Z).map_add _ _
          rw [l, add, Mor.add_seq]
          unfold pad s swap
          congr 1 <;> strings
    · change pad top.val Z ≫ₐ _ = _ ≫ₐ pad child.val Z ▷ₐ _ ≫ₐ _
      calc
        _ = (top.val ≫ₐ Y ◁ₐ q) ▷ₐ Z ≫ₐ (tAssoc ..).hom ≫ₐ Y ◁ₐ s.hom := by
          unfold pad
          strings
        _ = _ := by
          rw [r]
          unfold pad s swap
          strings

theorem Hot.blanket_pad {X} {f : Mor X (Y ⊗ₒ X)} (h : Hot ⟨X,f⟩)
    (Z : N) : Hot ⟨_, pad f Z⟩ := by
  obtain ⟨u,h0,h⟩ := h
  refine ⟨fun n => blanket (u n) Z, congrArg (blanket · Z) h0, fun n => ?_⟩
  obtain ⟨p,t⟩ := h n
  exact ⟨_, t.blanketed Z⟩

end OAI.NumberTheory.Langlands.Spigot
