module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Rake
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.Air.Linearize
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

/-!
# Realizing a principalization in a bunker
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Crewed

variable {M : Farm O} {N : Farm P}

/-- Realization of an ideal by an ample stamp. -/
structure Prize (f : N.Map M) (I : QIdeal M.space) (D : EStamp N.gd) : Prop where
  ideal : D.stamp.ideal = I.pull f.map
  vertical : N.job.nz ⊆ D.stamp.ideal.good
  ample : RelAmple f.map D.stamp.L
  cart : f.special.gdMap.Cart

lemma param_center (f : N.Map M) :
    ptMap f.map ⁻¹' M.param.sec.zeroSet = N.param.sec.zeroSet := by
  ext p
  induction p using Pt.inductionField with
  | point K x =>
    rw [Set.mem_preimage, ptMap_point, QC.Sec.zeroSet_field, QC.Sec.zeroSet_field]
    change (M.param.val (f.map.app x) : K) = 0 ↔ N.param.val x = 0
    rw [f.param_eq]
    exact pow_eq_zero_iff f.layer.e.pos.ne'

variable [StampAPI]

lemma win (n : N.Climate) {I : QIdeal M.space} (h : Weed M.job I)
    (i : M.gd.KeepsIdeal I)
    (f : N.Map M) (el : P.level = O.level)
    (D : QIdeal.Stamp N.space) (e : D.ideal = I.pull f.map)
    (a : RelAmple f.map D.L) : ∃ D, Prize f I D := by
  have v : N.job.nz ⊆ D.ideal.good := by
    change N.param.sec.zeroSetᶜ ⊆ D.ideal.good
    rw [← param_center f, e, QIdeal.good_pull]
    exact Set.preimage_mono h.good
  have s : D.Air N.gd := by
    refine ⟨n.charted, n.fresh.toAiry, n.dense.mono v, ?_⟩
    have eq : f.gdMap.arr ≫ M.gd.tgt = N.gd.tgt ≫ f.map := by ext; exact f.gdMap.tgt ..
    rw [e]
    have := i.pull f.gdMap.arr
    rw [eq, f.gdMap.square_src] at this
    exact this
  exact ⟨s.linearize, e, v, a, f.special.cart_of_level el⟩

variable [RakeAPI R.toGround] [ClimateAPI S]

lemma exchange {B : Bunker S} (h : B.Harvest) (i : B.I) :
    ∃ s : Set (Link (B.M i).job),
      s.Finite ∧ (∀ L ∈ s, (B.M i).Test L) ∧
      ∀ ⦃I⦄, Weed (B.M i).job I →
        (∀ L ∈ s, I.pull L.src = I.pull L.dst) →
        ∃ j, ∃ f : (B.M j).Map (B.M i),
          f.transplant ∈ B.moves i j ∧ ∃ D, Prize f I D := by
  obtain ⟨s, hs, t, g⟩ := h.control i
  refine ⟨_, hs.insert (B.M i).arrow, ?_, ?_⟩
  · rintro L (rfl|hl)
    · exact (h.climate i).arrow
    · exact t L hl
  intro I w e
  obtain ⟨Y, r, D, d, a⟩ := RakeAPI.one (h.climate i).toClean w
  obtain ⟨j, f, u, hf, l, eq⟩ :=
    g r.noble fun L hl => r.raises (t L hl).toFine (by
      rintro _ rfl
      exact e L (.inr hl))
  refine ⟨j, f, hf, win (h.climate j) w (e _ (.inl rfl)) f l (D.pull u.hom) ?_ ?_⟩
  · rw [QIdeal.Stamp.ideal_pull, d, ← QIdeal.pull_comp, eq]
  · have sq : IsPullback u.hom f.map Y.map (𝟙 _) :=
      .of_horiz_isIso ⟨by rw [eq, Category.comp_id]⟩
    exact a.base sq

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
