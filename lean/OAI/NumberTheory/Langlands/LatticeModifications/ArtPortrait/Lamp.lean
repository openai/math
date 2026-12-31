module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Scene.Prism

import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Show
import OAI.NumberTheory.Langlands.AG.GD.PolarPower
import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Filter
import OAI.NumberTheory.Langlands.AG.EQCDescent
import OAI.NumberTheory.Langlands.AG.PicEquivalence
import OAI.NumberTheory.Langlands.AG.GD.WeakRestrict

/-! Descent along the unframing quotient; assembling beams. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

open Wall Shape

section

variable {k : Type} [Field k] {X Y : Space k}
  {G : GD X} {f : X ⟶ Y}

private lemma ff (F : G.Map (GD.discrete Y) f) (h : Honest G f) : F.FF := by
  intro A x y a ha
  obtain ⟨b,hb,u⟩ := h x y (ha.src.symm.trans ha.tgt)
  refine ⟨b,⟨hb,?_⟩,fun c hc ↦ u c hc.1⟩
  exact (F.src b).trans ((congrArg f.app hb.src).trans ha.src.symm)

lemma descent : Descent := by
  intro k _ X Y G f F sur hon
  have := (ff F hon).pull_isEquivalence sur.fpqc
  exact EPic.pull_bijective F

private lemma arr_ext {H : GD Y} {a b : GD.Map G H f} (e : a.arr = b.arr) : a = b := by
  cases a; cases b; cases e; rfl

private lemma reflect (F : G.Map (GD.discrete Y) f) (h : Honest G f) (sur : ZarSurj f)
    (x : EPicR (GD.discrete Y)) (hx : EPicR.pull F x ∈ G.weak) :
    x ∈ (GD.discrete Y).weak := by
  obtain ⟨L,e⟩ := (ff F h).exists_lift ((GD.discrete Y).restrictMap f) (𝟙 _) rfl
  apply (GD.weak_restrict_iff sur).mp
  change EPicR.pull _ x ∈ _
  have eq : (GD.discrete Y).restrictMap f = L.trans F := arr_ext e.symm
  rw [eq, EPicR.pull_comp]
  exact GD.weak_pull _ hx

-- Same trivial equivariance as Bake
lemma trivial_action (L : QC.Line X) : ∃ M : ELine (GD.discrete X), M.val = L := by
  let M : EQC (GD.discrete X) := {
    val := L.sheaf
    act {A x y} _ h := by
      have : x = y := h.src.symm.trans h.tgt
      subst y
      exact LinearMap.id
    act_bij {A x y} _ h := by
      have : x = y := h.src.symm.trans h.tgt
      subst y
      exact Function.bijective_id
    act_act {A x y z} _ _ _ h i _ _ v := by
      have e : x = y := h.src.symm.trans h.tgt
      have d : y = z := i.src.symm.trans i.tgt
      subst z y
      rfl
    map_act {A T x y x' y'} _ _ _ h h' _ _ _ _ := by
      have e : x = y := h.src.symm.trans h.tgt
      have d : x' = y' := h'.src.symm.trans h'.tgt
      cases e
      cases d
      rfl
  }
  exact ⟨⟨M,L.isLine⟩,rfl⟩

end

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S} {Y : Special O}

variable [S.DuneLaw] [ChartedAPI R.k] [AmpleAPI] [TargetLocal (k := R.k) Separated]

lemma mounted (g : Gallery S) (v : Y.Valid) : Exhibit Y D :=
  exhibit g v (fun _ h ↦ descent _ (publish_zarSurj _) h)

private lemma beam (g : Gallery S) (v : Y.Valid) (p : Scene Y D) : p.Beam := by
  have d := (mounted g v).display p
  refine ⟨d,House.charted R.p d.proper,reflect _ d.honest d.surj,
    fun M _ ↦ GD.positive_discrete_of_ample (L := M),?_⟩
  obtain ⟨L,hL⟩ := (g.loci p.a).exists_ample
  obtain ⟨M,e⟩ := trivial_action L
  exact ⟨M,e.symm ▸ hL⟩

lemma flood [GD.PositiveAmpleAPI] (g : Gallery S)
    (v : Y.Polarized) (high : (1 : ℕ∞) ≤ O.level) (p : Scene Y D)
    (day : p.Day) : Backlit p :=
  p.backlit descent g v high (beam g v.toValid p) day

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
