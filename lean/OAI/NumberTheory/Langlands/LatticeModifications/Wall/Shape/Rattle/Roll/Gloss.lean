module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ratemeter
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Varnish
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WashHdr

/-!
# Glossy rolls meet the price seam.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {B : Ordnance r.dst} {m n : ℕ} {F : R.Alg}

variable {o : r.Spark A} {f : Fuel o}

namespace Roll

structure Gloss (f : Fuel o) (p : r.Roll A f.M B m n) : Prop extends p.Echoes where
  varnish (z d) : p.Varnish z d (p.dot (f.pulp z d))

variable (p : r.Roll A f.M B m n)

/-- Price of a vertical class on the port. -/
def cite (g : VDivR f.M.param) :=
  EPicR.pull p.berth (EPicR.pull p.back.special.gdMap (f.M.cl g))

def gap (j : S.Panel) :=
  EPicR.pull p.bass' (EPicR.cls (r.dst.widthLine (r.perm j))) -
  EPicR.pull p.bass (EPicR.cls (S.widthLine j))

lemma cite_zero : p.cite 0 = 0 := by
  unfold cite
  rw [map_zero,map_zero,map_zero]

lemma gap_leg (i : R.I) (j : (S.profile i).Leg) :
    p.gap ⟨i,.inl j⟩ =
      let e := ((S.profile i).word.get j).factor
      EPicR.cls ((r.dst.toneChar i (.inl ((r.tip i).leg j)) e false).pull p.bass').line -
      EPicR.cls ((S.toneChar i (.inl j) e false).pull p.bass).line := by
  rw [gap,EPicR.pull_cls,EPicR.pull_cls]
  let j' := (r.tip i).leg j
  change EPicR.cls ((r.dst.toneChar i (.inl j')
    (((r.tip i).dst.word.get j').factor) false).pull p.bass').line - _ = _
  rw [(r.tip i).word_leg]
  rfl

variable {p}
private lemma char_ext {G H : p.foyer.Char}
    (e : ∀ {F} (a : p.foyer.arr F), G.fn a = H.fn a) : G = H := by
  have g : @GD.Char.fn _ _ _ _ G = @GD.Char.fn _ _ _ _ H := by funext _ a; exact e a
  cases G
  cases H
  cases g
  rfl

lemma Echoes.bass (g : p.Echoes) (a : p.foyer.arr F) :
    r.Rivets (p.bass.arr.app a).actor (p.bass'.arr.app a).actor := by
  have h := (g.rivets a).lower (le_min p.one p.one')
  rw [Actor.lower_lower,Actor.lower_lower] at h
  exact h

lemma Echoes.cold_gap (g : p.Echoes) (j)
    (c : ∀ z : r.Hot, r.left z.h ≠ j ∧ r.right z.h ≠ j) :
    p.gap j = 0 := by
  rcases j with ⟨i,j|j⟩
  · have hj : (r.tip i).Cool j := by
      intro a h
      constructor
      · intro e
        apply (c ⟨i,a,h⟩).1
        rw [show j = (r.tip i).fst h from Fin.ext e]
        rfl
      · intro e
        apply (c ⟨i,a,h⟩).2
        rw [show j = (r.tip i).snd h from Fin.ext e]
        rfl
    rw [gap_leg]
    exact sub_eq_zero.mpr (congrArg (fun χ => EPicR.cls χ.line)
      (char_ext fun a => ((g.bass a).tone_leg j hj _ _).symm))
  · rw [gap,EPicR.pull_cls,EPicR.pull_cls]
    change EPicR.cls ((r.dst.toneChar i (.inr j) () true).pull p.bass').line -
      EPicR.cls ((S.toneChar i (.inr j) () true).pull p.bass).line = _
    exact sub_eq_zero.mpr (congrArg (fun χ => EPicR.cls χ.line)
      (char_ext fun a => ((g.bass a).tone_aux j _ _).symm))

lemma Gloss.reflection (g : p.Gloss f) (z : r.Hot) (d : z.a.Mode)
    (fd : d.back = false) (tax) :
    p.cite (f.charge z d tax) =
      EPicR.cls (p.oil' z d).line - EPicR.cls (p.oil z d).line := by
  change EPicR.pull p.berth (EPicR.pull p.back.special.gdMap
    (EPicR.pull f.M.gdSp (VDivR.cls (f.charge z d tax)))) = _
  rw [Fuel.charge_class,EPicR.pull_cls,EPicR.pull_cls,EPicR.pull_cls]
  change RealCoeff.of (p.dot (f.pulp z d)).L.dual.cls = _
  rw [(g.varnish z d).dual_cls fd,map_sub]
  rfl

open Classical

lemma Gloss.sound (g : p.Gloss f) (j : S.Panel) :
    p.cite (f.blend (Pi.single j 1)) = p.gap j := by
  by_cases h : ∃ z : r.Hot, j = r.left z.h ∨ j = r.right z.h
  · obtain ⟨z,k⟩ := h
    have e : j.1 = z.i := by rcases k with rfl | rfl <;> rfl
    have oth (u : r.Hot) (_ : u ∈ Finset.univ) (ne : u ≠ z) :
        f.slot u (Pi.single j 1) = 0 := by
      have l : r.left u.h ≠ j := fun h => ne (Hot.ext ((congrArg Sigma.fst h).trans e))
      have r : r.right u.h ≠ j := fun h => ne (Hot.ext ((congrArg Sigma.fst h).trans e))
      simp [Fuel.slot,l,r]
    change p.cite (∑ u, f.slot u (Pi.single j 1)) = _
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z) oth,Fuel.slot]
    have ne : r.left z.h ≠ r.right z.h := r.left_ne_right z.h
    rcases k with rfl|rfl
    · rw [Pi.single_eq_same,Pi.single_eq_of_ne ne.symm,one_smul,zero_smul,add_zero,Rattle.left,
        gap_leg,(r.tip z.i).word_fst]
      exact g.reflection z z.lpf rfl _
    · rw [Pi.single_eq_same,Pi.single_eq_of_ne ne,one_smul,zero_smul,zero_add,Rattle.right,
        gap_leg,(r.tip z.i).word_snd]
      exact g.reflection z z.rpf rfl _

  · have c (z : r.Hot) : r.left z.h ≠ j ∧ r.right z.h ≠ j :=
      ⟨fun e => h ⟨z,.inl e.symm⟩,fun e => h ⟨z,.inr e.symm⟩⟩
    rw [g.toEchoes.cold_gap j c,f.quiet,cite_zero]
    intro i a s
    exact ⟨Pi.single_eq_of_ne (c ⟨i,a,s⟩).1 _,Pi.single_eq_of_ne (c ⟨i,a,s⟩).2 _⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma Gloss.seam (g : p.Gloss f) (k : ℕ) :
    (f.cask.flame k).toHdr.Seam p.back p.arch.spMap := by
  let a := (f.cask.flame k).toHeat
  let d (j) := f.blend (Pi.single j 1)
  let h := Hdr.ofDyes r a d
  have seam : h.Seam p.back p.arch.spMap := by
    refine Hdr.seam_ofDyes a d p.back p.arch.spMap p.one p.one' (fun j => ?_)
    rw [Special.pull_low,Special.pull_low]
    refine (g.sound j).trans (congrArg₂ (· - ·) ?_ ?_)
    · exact (EPicR.pull_comp p.right _ _).trans (EPicR.pull_comp p.arch.spMap _ _)
    · exact (EPicR.pull_comp p.left _ _).trans (EPicR.pull_comp p.berth _ _)
  intro w
  have basis : (∑ j, w j • (Pi.single j 1 : S.Panel → ℝ)) = w := by
    ext j
    simp [Pi.single_apply]
  have e : f.blend w = h.dye w := by
    have g := congrArg f.blend basis
    rw [map_sum] at g
    simp only [map_smul] at g
    exact g.symm
  have q : (f.cask.flame k).toHdr.price w = h.price w :=
    congrArg (fun g => f.M.farm.hrz w + f.M.farm.cl g) e
  exact (congrArg (fun z => EPicR.pull p.berth (EPicR.pull p.back.special.gdMap z)) q).trans
    (seam w)

end Roll
end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
