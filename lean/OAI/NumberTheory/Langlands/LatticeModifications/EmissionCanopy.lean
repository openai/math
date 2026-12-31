module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Proud
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Patch.Baseline
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
# Short tile paths
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac


lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.TempoBand.singleton {I : Type} {U : UFrame I}
    {β : TempoBand U} {a : Card U} (ht : β.time a.tempo) (ne : a.shape.Nonempty) :
    β.Over {a} a.shape where
  valid := Deck.valid_singleton _ (β.valid ht)
  nonempty := Finset.singleton_nonempty _
  shape := by simpa
  sub := by simp
  all := by intro _ h; rw [Finset.mem_singleton] at h; rw [h]; exact ht

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sunrise.landing {K : Ac.{0}} [Tensor K] {I : Type}
    {U : UFrame I} {β : TempoBand U} {t : Tempo U}
    {R : Theme I} {x : Years K R} {p : x.Buttons} {s : ℕ → ℕ} {A : R.Patch}
    {c F : Face} (h : x.Sunrise β p s A F) (sub : c ⊆ F) (ht : β.time t) (n : ℕ) :
    A.Fits β c F ((A.landing F t n).stop F) := by
  refine Theme.Patch.fits ⟨sub,le_rfl⟩ ht ?_
  let a : Card U := ⟨t,F,n⟩
  have o : β.Over {a} F := β.singleton ht h.nonempty
  have m := Theme.Patch.ok_button o.valid (h.can o)
  have e : ({a} : Deck U).tray = fun i => {a.ticket i} :=
    funext fun _ => Finset.image_singleton _ _
  rw [e] at m
  exact m

variable {I : Type} {U : UFrame I} {S : Theme I}
variable {K : Ac.{0}} [Tensor K] {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
variable {A : S.Patch} {β : TempoBand U} {g F : Face} {i j : S.Pad U}

abbrev _root_.OAI.NumberTheory.Langlands.LatticeModifications.Theme.Patch.Tile (A : S.Patch) (β : TempoBand U) (g F : Face) :=
  ((A.sector U g F).zone β).Tile

namespace Years.Ground

variable [Theme.GrowLaw] (h : x.Ground β p s A g F)
include h

lemma tile (hi : A.Fits β g F i) (hj : A.Fits β g F j)
    (s : i.tempo.Step j.tempo) (p : i.pal ⊆ j.pal) (n : i.name ≠ j.name) :
    ∃ m, A.Tile β g F i j m :=
  h.era.valid.has_tile ⟨hi,hj,s,p,n⟩

lemma corner (hi : A.Fits β g F i) (hj : A.Fits β g F j) (s : i.tempo.Step j.tempo) :
    ∃ k : S.Pad U,
      k.tempo = j.tempo ∧ k.pal = F ∧
      (∃ m, A.Tile β g F i k m) ∧
      (∃ n, A.Tile β g F j k n) :=
  let name := i.name + j.name + 1
  let t := h.landing h.sub hj.in_time name
  ⟨(A.landing F j.tempo name).stop F,rfl,rfl,
    h.tile hi t s hi.pal.2 (show i.name ≠ name by omega),
    h.tile hj t ⟨le_rfl,(β.valid hj.in_time).separated⟩ hj.pal.2
      (show j.name ≠ name by omega)⟩

lemma corner_same (hi : A.Fits β g F i) (hj : A.Fits β g F j) (e : i.tempo = j.tempo) :
    ∃ k : S.Pad U,
      k.tempo = j.tempo ∧ k.pal = F ∧
      (∃ m, A.Tile β g F i k m) ∧
      (∃ n, A.Tile β g F j k n) :=
  h.corner hi hj (by rw [e]; exact ⟨le_rfl,(β.valid hj.in_time).separated⟩)

lemma canopy (hi : A.Fits β g F i) (hj : A.Fits β g F j) (le : i.tempo ≤ j.tempo) :
    ∃ k l : S.Pad U,
      k.tempo = hybrid i.tempo j.tempo ∧ k.pal = F ∧
      l.tempo = j.tempo ∧ l.pal = F ∧
      (∃ m, A.Tile β g F i k m) ∧
      (∃ m, A.Tile β g F k l m) ∧
      (∃ m, A.Tile β g F j l m) := by
  have t := h.landing h.sub (β.mix hi.in_time hj.in_time le) i.name.succ
  obtain ⟨l,a,b,c,d⟩ := h.corner t hj ⟨⟨le.1,le_rfl⟩,(β.valid hj.in_time).separated⟩
  exact ⟨_,l,rfl,rfl,a,b,
    h.tile hi t ⟨⟨le_rfl,le.2⟩,(β.valid hi.in_time).separated⟩ hi.pal.2
      i.name.succ_ne_self.symm,
    c,d⟩

end Years.Ground

open scoped Classical in
lemma Years.Ground.reuse [Theme.GrowLaw] {B : S.Patch} {γ : TempoBand U} {g' F' : Face}
    {m : S.Records}
    (h : x.Ground β p s A g F) (hi : A.Fits β g F i) (hj : A.Fits β g F j)
    (t : B.Tile γ g' F' i j m) (ok : A.OK {i.card,j.card} m) :
    A.Tile β g F i j m :=
  let l : ((A.sector U g F).zone β).Link i j := ⟨hi,hj,t.step,t.pal,t.ne⟩
  ⟨l, ⟨h.era.valid.pair_layout l,ok⟩,t.agree₁,t.agree₂⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
