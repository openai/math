module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Post
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Extend
import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Build

/-! Tower links exist for all families of bounded rank. -/

noncomputable section
open Filter
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal.Swing

variable [D.Strict] {X : TowerFam M} (R : X.Lats)

omit [D.Strict] in
private theorem fits (h : s.FitsTower X) (a b : ℝ) :
    s.Fits ((R.down a).window (R.down b)) := by
  rcases le_total a b with hab|hab
  · refine (h.mul_const (b-a)).congr fun i => ?_
    have e := ((R i).down a).vol_down (sub_nonneg.mpr hab)
    rw [Lat.down_down, add_sub_cancel, ← mul_assoc] at e
    exact e.symm
  · exact s.bound_zero.congr fun i => (Lat.vol_zero ((R i).down_anti hab)).symm

variable {R} (S) {A : ℝ → ℝ → D.Obj}
variable (l : ∀ a b, P.Link ((R.down a).window (R.down b)) (A a b))

set_option backward.isDefEq.respectTransparency false in
private def bars : Tower.Bars N where
  bar := A
  trim ha hb := (l _ _).map (l _ _) (fun i => (R i).bars.trim ha hb)
  shift t _ _ _ _ ha hb := S.mapSemi (l _ _) (l _ _) t
    (fun i => (R i).bars.shift t ha hb) (fun i => (R i).bars.semi_shift t ha hb)
  semi_shift _ _ _ _ _ _ _ := S.semi ..

  trim_self {a b} z := by
    have e : (fun i => (R i).bars.trim (le_refl a) (le_refl b)) = fun i => Obj.id _ :=
      funext fun i => Obj.Hom.ext fun x => (R i).bars.trim_self x
    erw [e, (l a b).map_id]
    rfl
  inj h := Link.injective _ _ fun i => (R i).bars.inj h
  surj h := Link.surjective _ _ fun i => (R i).bars.surj h
  exact h k := by
    rw [← Link.cut_range, ← Link.cut_ker]
    exact congrArg _ (funext fun i => (R i).bars.exact h k)
  shift_zero ha hb z := by
    rw [← Obj.Hom.toAdd_apply, ← S.mapSemi_zero]
    congr 1
    exact S.mapSemi_congr _ _ rfl (fun i => funext fun _ => (R i).bars.shift_zero _ _ _)
  shift_shift s t _ _ _ _ _ _ ha hb hc hd z := by
    rw [← AddMonoidHom.comp_apply, ← S.mapSemi_comp]
    congr 1
    exact S.mapSemi_congr _ _ rfl (fun i => funext fun _ => (R i).bars.shift_shift s t _ _ _ _ _)

set_option backward.isDefEq.respectTransparency false in
omit [D.Strict] in
private theorem bar_iso (T : Tower N) (a b : ℝ) {L K : T.Lat}
    (ha : T.tail a = L) (hb : T.tail b = K) :
    ∃ e : T.bar a b ≅ₒ L.window K, ∀ x,
      e (T.see a b x) = L.cls K ⟨_, ha.le x.property⟩ := by
  subst L; subst K
  use (T.tailIso a b).symm
  intro x
  apply (T.tailIso a b).injective
  simp

omit [D.Strict] in
private theorem bar_isos (T : Tower N) :
    ∃ e : ∀ a b, T.bar a b ≅ₒ
        ((T.tail 0).down a).window ((T.tail 0).down b),
      ∀ t {a b c d} (ha : c ≤ a+t) (hb : d ≤ b+t) z,
        Lat.peekShift t _ _ _ _ (e a b z) = e c d (T.bars.shift t ha hb z) := by
  have h (a) : T.tail a = (T.tail 0).down a := by simp [Lat.tail_down]
  choose e he using fun a b => bar_iso T a b (h a) (h b)
  use e
  intro t a b c d ha hb z
  obtain ⟨x, rfl⟩ := T.surj a b z
  rw [Lat.peekShift_eq t ((T.tail 0).down_down_le ha) ((T.tail 0).down_down_le hb),
      he, T.bars_shift_see]
  erw [he, Lat.shiftWin_cls]

private theorem grid_exists :
    Nonempty (S.Grid R ((bars S l).tower.tail 0)) := by
  obtain ⟨e, he⟩ := bar_isos (bars S l).tower
  refine ⟨(fun a b => (l a b).relink (e a b)), ?_⟩
  intro t a b c d ha hb z
  obtain ⟨w, rfl⟩ := (e a b).surjective z
  erw [he t ha hb, Tower.Bars.tower_shift, S.post_relink]
  congr 1
  unfold bars
  dsimp only
  congr 1
  exact S.mapSemi_congr _ _ rfl (fun i => Lat.peekShift_eq t
    ((R i).down_down_le ha) ((R i).down_down_le hb))

/-- A tower link at any choice of anchor lattice. -/
public theorem hasTowerRoot (h : s.FitsTower X) (L : X.Lats) :
    ∃ x, ∃ l : S.TLink X x, l.root = L := by
  obtain ⟨G⟩ := grid_exists S (fun a b => P.root (fits L h a b))
  obtain ⟨l, _, e, _⟩ := G.extend
  exact ⟨_, l, e⟩

public theorem hasTower (h : s.FitsTower X) (L : X.Lats) :
    ∃ x, ∃ l : S.TLink X x, l.Bound L :=
  let ⟨x, l, e⟩ := S.hasTowerRoot h L
  ⟨x, l, e ▸ l.bound_root⟩

end StagePortal.Swing
end OAI.NumberTheory.ShaFiniteness
