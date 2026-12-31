module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Slab
public import OAI.NumberTheory.Langlands.LatticeModifications.Operator
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Moving pencils

A functor moving unit packets moves staged pencils, hence translates
interior prices by display through a common probe.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open DG Lab _root_.CategoryTheory

variable {ι : Type} {S : Test ι} {F : Enh S.T S.T} {v : ι → ℝ}

lemma Moves.slab_stage {σ : Type} [Finite σ] {g : σ → ℕ}
    {α : Probe.Pencil g S.T} {s : Stencil σ ι}
    (m : S.Moves F v) (a : S.Staged α s) (w : σ → ℂ) :
    ∃ t, S.Staged (F.comp α) t ∧ t.route w = s.route w - rc v := by
  obtain ⟨u,e⟩ : ∃ u, qr u = v := by
    obtain ⟨x,hx,_,_⟩ := a 0
    obtain ⟨y,_,hy,_⟩ := m x hx
    exact ⟨S.label y - S.label x, by rw [map_sub,hy]; abel⟩
  let t : Stencil σ ι := ⟨s.origin + u, s.dir⟩
  have o : t.origin = s.origin + u := rfl
  have mat : t.mat = s.mat := rfl
  refine ⟨t, ?_, ?_⟩
  · intro z
    obtain ⟨x,hx,lx,⟨i⟩⟩ := a z
    obtain ⟨y,hy,ly,⟨j⟩⟩ := m x hx
    refine ⟨y, hy, ?_, ⟨F.h.mapIso i ≪≫ j⟩⟩
    have h : t.label z = S.label x + u := by
      rw [lx,Stencil.label,Stencil.label,o,mat]
      abel
    have k : qr (S.label y) = qr (t.label z) := by rw [ly,h,map_add,e]
    ext d
    have k' := congrFun k d
    rw [qr_apply,qr_apply] at k'
    exact_mod_cast k'
  · rw [Stencil.route_apply,Stencil.route_apply,o,mat,map_add,e,map_add]
    abel

private lemma via_display {A B C : TriCat} {P : Price A} {Q : Price B} {R : Price C}
    {f : A ⥤ B} {g : B ⥤ C} {h : A ⥤ C}
    (a : TriCat.Exact f) (b : Q.Display R g) (c : P.Display R h)
    (e : ∀ X, g.obj (f.obj X) = h.obj X) :
    P.Display Q f where
  exact := a
  charge X := by rw [← b.charge, e, c.charge]
  high := by intro p X; rw [← b.high_iff, e, c.high_iff]; exact id
  low := by intro p X; rw [← b.low_iff, e, c.low_iff]; exact id

private lemma sub_tube {L : Lab ι} {z} (hz : z ∈ L.tube) : z - rc v ∈ L.tube :=
  by rwa [mem_tube, map_sub, im_rc, sub_zero]

variable [Probe.PricingAPI] [PianoLaw] [OperatorLaw] {d : ℕ}
variable {C : DGCat.{0}} [Stable C] (P : {p : Price C.triCat // p.Complete}) {h : S.Feasible C}

lemma Moves.slab_display (m : S.Moves F v) (r : S.Rich d) {z} (hz : z ∈ S.cone.tube) :
    ((S.venue P.val h).P.price (z - rc v)).Display
      ((S.venue P.val h).P.price z) (F.pre C).h := by
  obtain ⟨σ,_,g,s,α,w,a,rfl,at'⟩ := r.operator hz
  obtain ⟨t,b,e⟩ := m.slab_stage a w
  rw [← e]
  exact via_display (F.pre C).exact
    (a.display r P at'.mem hz)
    (b.display r P at'.mem (by rw [e]; exact sub_tube hz))
    (fun X => DGCat.Obj.comp_assoc X F α)

lemma Moves.slab_quote [TariffLaw] (m : S.Moves F v) (r : S.Rich d)
    {z} (hz : z ∈ S.cone.ctube) :
    (S.venue P.val h).P.Quotes (S.venue P.val h).P (F.pre C).h.obj (z - rc v) z 1 := by
  have b := (r.priced P.property).bench
  exact Chart.Quotes.extend b b (continuous_id'.sub continuous_const) continuous_id'
    (fun _ hx => S.cone.tube_subset_ctube (sub_tube hx))
    (fun _ hx => S.cone.tube_subset_ctube hx)
    (fun _ hx => .of_display b b (sub_tube hx) hx (m.slab_display P r hx))
    hz

end OAI.NumberTheory.Langlands.LatticeModifications.Test
