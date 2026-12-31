module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film

/-! Special-stage variant of the argument in Louver. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film
open _root_.CategoryTheory AG Space GD Rain Filter

variable {R : Roster} {S : Shape R} {B : Set R.I} {a : ℕ} {q : Eon}
variable [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E]

variable {D : Setting R} {X : Film D S}
  (h : q.Valid (S.arrow B) a) (m : Louver S B q.l)

include m
lemma onKey {e : (X.O.level : ℕ∞) ≤ q.l}
    (t : h.brooch.Taut X.screen e) : X.OnKey h.brooch e B := by
  let c := h.brooch
  let v : c.markedSpace X.screen e ⟶ S.atlas q.l := pb.snd .. ≫ c.f
  have calcSet (δ) : X.key c e B δ =
      X.home c e δ ∩ ptMap (X.wall c e ≫ v) ⁻¹' m.clear := by
    ext p
    simp only [key, home, Set.mem_inter_iff, Set.mem_preimage, ptMap_comp]
    generalize ptMap (X.wall c e) p = z
    constructor
    · rintro ⟨P,y,i,d,s,rfl,b⟩
      refine ⟨⟨_,_,_,_,s,rfl⟩,?_⟩
      rw [ptMap_point, show v.app y = _ from s.low.symm]
      exact (m.view ..).2 b.subset
    · rintro ⟨⟨P,y,i,d,s,rfl⟩,hp⟩
      rw [ptMap_point, show v.app y = _ from s.low.symm] at hp
      exact ⟨_,_,_,_,s,rfl,Set.Subset.antisymm ((m.view ..).1 hp)
        (h.brooch_basic _ _ _ s.low)⟩
  refine ⟨t,fun δ => ?_,fun δ => ?_⟩
  · rw [calcSet]
    exact (isOpen_home t δ).inter (m.op.preimage (continuous_ptMap _))
  · rw [calcSet]
    exact (stable_home t δ).inter (m.stable.preimage
      ((X.hearth c e).equivariant.trans c.stage.equivariant).map)

omit m
variable (X)

lemma temperate_proof [ChartDimAPI R.k] [CourtyardAPI R.k]
    (b : Rainbows S)
    (chart : ∀ {B a} {q : Eon} (h : q.Valid (S.arrow B) a), Charted h.sign)
    (ok : X.screen.Valid) (cY : Charted X.Y.space) : X.Temperate := by
  intro B
  filter_upwards [b.firm B] with a hf
  obtain ⟨l,hl⟩ := eventually_atTop.mp (b.louver B)
  filter_upwards [Eon.high_valid (S.arrow B) a,Eon.high_large X.O.level,Eon.high_large l,
    b.full (O := X.screen) ok a] with q h high m piece
  let e := ENat.natCast_le_natCast.mpr high.2.2
  have k := onKey h (hl _ m.2.2).some (X := X) (b.taut ok h e)
  have c : Charted h.brooch.Z := (chart h).pb (S.atlas_pqp _).charted
    ((S.arrow B).atlas_pqp _).charted _ _
  refine ⟨h,e,k,hf q h,c, cY.pb c (S.atlas_pqp _).charted _ _, ?_, ?_⟩
  · exact (X.hearth h.brooch e).act.fresh
  · rintro rfl
    exact piece h e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film
