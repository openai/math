module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Truncate

/-!
# Testing selectors on the substrate

Every rational point over Q sees a White Badge (even fixing a full lift of
the atlas base). And White sightings there read the clopen of Q, equivalently
membership on the farm in the support of the handle fee.
-/

public section

namespace OAI.NumberTheory.Langlands

open AG Space _root_.CategoryTheory

lemma AG.ClosedImm.lift_ratPt {k : Type} [Field k] {X Y : Space k} {f : X ⟶ Y}
    (h : ClosedImm f) (v : Set X.Pt) (y : Y (.of k k)) :
    ratPt y ∈ ptMap f '' v ↔ ∃ x, f.app x = y ∧ ratPt x ∈ v := by
  constructor
  · rintro ⟨p,hp,e⟩
    have t : ratPt y ∈ Set.range (ptMap f) := ⟨p,e⟩
    rw [h.defines.pt_range, ratPt, QIdeal.mem_vanishing] at t
    obtain ⟨x,rfl⟩ := (h.defines.mem y).mpr (bot_unique t)
    rw [← ptMap_ratPt] at e
    exact ⟨x,rfl,(h.pt.injective e ▸ hp)⟩
  · rintro ⟨x,rfl,hx⟩
    exact ⟨_,hx,ptMap_ratPt _ _⟩

namespace LatticeModifications.Wall.Shape.Center.Latch
variable {R : Roster} {S : Shape R} {c : S.Center} {n : ℕ+}
  {O : Layer S}

section
variable {T : Trait S} (L : c.Latch T n) {D : Setting R}
  (r : Reading D O) {h : L.level ≤ O.level}

lemma white_over (y : (L.cloak.Q.twist O.reed h).space R.home) (x : S.atlas ⊤ R.home)
    (e : O.spBase.app ((L.cloak.Q.twist O.reed h).map.app y) =
      (S.forget le_top).app x) :
    ∃ (b : Badge S R.home) (d : D.Stone), b.White ∧
      r.pick b.inspector d = (L.cloak.Q.twist O.reed h).map.app y ∧
      b.data = x := by
  obtain ⟨b,hb,w⟩ := L.basic (x := x) <| by
    refine ⟨(L.cloak.Q.twistMap h).app y,?_⟩
    rw [← comp_app,(L.cloak.Q.twist_pullback h).w,comp_app]
    unfold Reed.focus
    rw [comp_app,show O.reed.base = O.spBase from rfl,e,forget_forget]
  obtain ⟨d,hd⟩ := r.surj b.inspector _ (show _ = (S.forget le_top).app b.data from
    hb.symm ▸ e)
  exact ⟨b,d,w,hd,hb⟩

lemma white_exists (y : (L.cloak.Q.twist O.reed h).space R.home) :
    ∃ (b : Badge S R.home) (d : D.Stone), b.White ∧
      r.pick b.inspector d = (L.cloak.Q.twist O.reed h).map.app y := by
  have pos : (0 : ℕ∞) < O.level := by exact_mod_cast Nat.succ_le_iff.mp (L.pos.trans h)
  obtain ⟨b,d,w,u,-⟩ := L.white_over r y _ (forget_pad pos le_top _).symm
  exact ⟨b,d,w,u⟩

end

variable {A : Ordnance S} {X : A.Cell O}
  (L : c.Latch A.T n) {q : X.Over L.M} (B : A.Body)

include B in
lemma over_face {y : X.farm.special.space R.home}
    (hy : ratPt y ∈ X.farm.supp (L.cloak.face q)) :
    ∃ z, (L.cloak.Q.twist O.reed q.le).map.app z = X.farm.special.map.app y ∧
      ∀ v, ∀ f : L.cloak.Handle q v,
        (ratPt y ∈ X.farm.supp f.fee ↔ ratPt z ∈ v) := by
  rw [L.cloak.face_supp q B,Set.mem_preimage,ptMap_ratPt] at hy
  have cl : ClosedImm (L.cloak.qHom.twist O.reed q.le) :=
    L.cloak.qHom.twist_closed L.cloak.q_closed
  obtain ⟨z,e,-⟩ := (cl.lift_ratPt _ _).mp hy
  refine ⟨z,?_,fun v f => ?_⟩
  · rw [← L.cloak.qHom.twist_map,comp_app,e,← comp_app,q.proj_snd]
    rfl
  · rw [f.fee_supp B,Set.mem_preimage,ptMap_ratPt,← e,← ptMap_ratPt]
    exact cl.pt.injective.mem_set_image

variable {L} {v : Set (L.cloak.Q.twist O.reed q.le).space.Pt}
  (f : L.cloak.Handle q v) {D : Setting R}

include B

lemma supp_fee_subset : X.farm.supp f.fee ⊆ X.farm.supp (L.cloak.face q) := by
  rw [f.fee_supp B,L.cloak.face_supp q B]
  exact Set.preimage_mono (Set.image_mono (Set.subset_univ _))

variable (L)

lemma face_white (r : Reading D O) {y : X.farm.special.space R.home}
    (hy : ratPt y ∈ X.farm.supp (L.cloak.face q))
    (x : S.atlas ⊤ R.home) (e : (S.forget le_top).app x = X.farm.special.base.app y) :
    ∃ (b : Badge S R.home) (d : D.Stone), b.White ∧
      r.pick b.inspector d = X.farm.special.map.app y ∧ b.data = x := by
  obtain ⟨z,hz,-⟩ := L.over_face B hy
  rw [← hz]
  exact L.white_over r z x (by rw [hz,e]; rfl)

variable {L}

lemma Selects.test_fee {r : Reading D O} {U}
    (hs : L.Selects r q.le U v)
    {y : X.farm.special.space R.home} (hy : ratPt y ∈ X.farm.supp (L.cloak.face q))
    {b : Badge S R.home} {d} (w : b.White)
    (e : r.pick b.inspector d = X.farm.special.map.app y) :
    ratPt y ∈ X.farm.supp f.fee ↔ d ∈ U := by
  obtain ⟨z,hz,t⟩ := L.over_face B hy
  rw [t]
  exact hs.test z b d w (hz.trans e.symm)

end LatticeModifications.Wall.Shape.Center.Latch
end OAI.NumberTheory.Langlands
