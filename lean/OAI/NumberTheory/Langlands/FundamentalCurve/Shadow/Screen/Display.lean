module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stable
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pencil
public import OAI.NumberTheory.Langlands.DiffusePencil
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# From pool to measured tensor category

We can check units and diffuseness in one word at a time using
realization in a measured tensor category, assuming realization
detects units on each word.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Screen
open scoped Ac

variable {k V : Type} [Field k] {P : Pool V}
variable {C : Ac.{0}} [Tensor C] {L : V → C}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
variable {d : Model k P}

structure Display (s : Screen L d) (F : TFun C D) : Prop where
  pos (u : P.Word) : 0 < len D (F (u.objAt L))
  detect (u : P.Word) (f : Mor (u.objAt L) (u.objAt L)) :
    (F.map f).IsIso → f.IsIso
  inj (u) : Function.Injective (s.put u)
  mem (u f) : s.put u f ∈ d.onWord u.rows
  exists_put (u : P.Word) {x} : x ∈ d.onWord u.rows → ∃ f, s.put u f = x
  aid (u : P.Word) : s.put u (aid (u.objAt L)) = 1
  add (u f g) : s.put u (f + g) = s.put u f + s.put u g
  seq (u f g) : s.put u (f ≫ₐ g) = s.put u g * s.put u f
  pair (u v : P.Word) (h) (f : Mor (u.objAt L) (u.objAt L)) (g : Mor (v.objAt L) (v.objAt L)) :
    s.put (u.pair v h) (f ⊗ₐ g) = s.put u f * s.put v g
  move (u : P.Word) (p) (f : Mor (u.objAt L) (u.objAt L)) :
    d.move p (s.put u f) = s.put (u.move p) f

variable {s : Screen L d}

theorem Stable.display (h : s.Stable) (F : TFun C D)
    (pos : ∀ u : P.Word, 0 < len D (F (u.objAt L)))
    (detect : ∀ (u : P.Word) (f : Mor (u.objAt L) (u.objAt L)), (F.map f).IsIso → f.IsIso) :
    s.Display F :=
  { h with pos, detect }

namespace Display

open CategoryTheory.Langlands

variable {F : TFun C D} (h : s.Display F)

@[expose] def hp (h : s.Display F) (u : P.Word) :
    Mor (u.objAt L) (u.objAt L) →+* d.R where
  toFun := s.put u
  map_one' := h.aid u
  map_zero' := by
    have g := h.add u 0 0
    rw [add_zero] at g
    exact add_left_cancel (g.symm.trans (add_zero _).symm)
  map_add' := h.add u
  map_mul' _ _ := h.seq u _ _

@[simp] theorem hp_apply (u x) : h.hp u x = s.put u x := rfl


omit [Tensor D] in
theorem iso_of_monic {X : D} {x : Mor X X} (hx : x.Monic) : x.IsIso :=
  (len_faithful D).isIso_iff.mpr ⟨(len D).rk_monic hx, (len D).rk_monic hx⟩

omit [Tensor D] [Measured D] in
theorem monic_transfer {X Y : D} (e : IsoA X Y) {x : Mor X X} {y : Mor Y Y}
    (eq : x ≫ₐ e.hom = e.hom ≫ₐ y) :
    x.Monic ↔ y.Monic := by
  constructor
  · intro hx
    have g := e.inv_monic.seq (hx.seq e.hom_monic)
    rw [eq, ← Mor.seq_assoc] at g
    simpa using g
  · intro hy
    have g := e.hom_monic.seq hy
    rw [← eq] at g
    exact g.of_seq

variable [TensorMeasured D]
include h

theorem unit_iff (u : P.Word) (x : Mor (u.objAt L) (u.objAt L)) :
    IsUnit (s.put u x) ↔ (F.map x).Monic := by
  classical
  refine ⟨fun hx => ?_, fun hx => ((Mor.isUnit_iff x).mpr (h.detect u x
    (iso_of_monic hx))).map (h.hp u)⟩
  obtain ⟨t,ht⟩ := d.cover (hx.unit⁻¹.val)
  obtain ⟨v,hv⟩ := P.exists_word (t \ u.rows)
  have dis : Disjoint u.rows v.rows := hv.symm ▸ Finset.disjoint_sdiff
  let w := u.pair v dis
  have sub : t ⊆ w.rows := by simp [w,hv]
  obtain ⟨y,hy⟩ := h.exists_put w (d.mono sub ht)
  let Z := v.objAt L
  have hw : s.put w (x ▷ₐ Z) = s.put u x := by rw [h.pair,h.aid,mul_one]
  have hi : (x ▷ₐ Z).IsIso := by
    refine ⟨y, h.inj w ?_, h.inj w ?_⟩
    · rw [h.seq, hy, hw, h.aid]; exact hx.unit.inv_val
    · rw [h.seq, hy, hw, h.aid]; exact hx.unit.val_inv
  have hm := (monic_transfer _ (F.mul_nat_right x Z)).mpr (F.map_isIso hi).monic
  rw [(len_faithful _).monic_iff, rk_tensor_map, Length.rk_aid, len_tObj] at hm
  exact (len_faithful D).monic_of_rk (mul_right_cancel₀ (h.pos v).ne' hm)

theorem diffuse_diff (u : P.Word) (x : Mor (u.objAt L) (u.objAt L))
    (p : P.Move) (dis : Disjoint u.rows (u.rows.map p.emb)) :
    IsUnit (s.put u x - d.move p (s.put u x)) ↔ (F.map x).Diffuse := by
  let v := u.move p
  let w := u.pair v (by simpa only [v,Pool.Word.rows_move])
  let X := u.objAt L
  have g : h.hp w (x ▷ₐ X - X ◁ₐ x) = s.put u x - d.move p (s.put u x) := by
    rw [map_sub,hp_apply,hp_apply,h.pair,h.pair,h.aid,h.aid,h.move,mul_one,one_mul]
  rw [← g,hp_apply,h.unit_iff]
  unfold Mor.Diffuse
  rw [← monic_transfer (x := F.map x ▷ₐ F X - F X ◁ₐ F.map x) (F.mul X X) (by rw [Mor.sub_seq,F.mul_nat_right,
    F.mul_nat_left,AF.map_sub,Mor.seq_sub])]
  exact ⟨iso_of_monic, Mor.IsIso.monic⟩

omit h in
theorem avoiding (t : Finset P.I) : ∃ p : P.Move, ∀ i, p i ∉ t :=
  Place.exists_avoiding P.wire P.wire P.aleph0_le P.size
    (fun i => (P.fiber i).ge) _ (Pool.finite_small t)

theorem diffuse_iff (u : P.Word) (x : Mor (u.objAt L) (u.objAt L)) :
    d.Diffuse u.rows (s.put u x) ↔ (F.map x).Diffuse := by
  refine ⟨fun hx => ?_, fun hx => ⟨h.mem _ _,fun p dis => (h.diffuse_diff u x p dis).mpr hx⟩⟩
  obtain ⟨p,hp⟩ := avoiding u.rows
  have dis : Disjoint u.rows (u.rows.map p.emb) := by
    rw [Finset.disjoint_right]
    intro i hi
    obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hi
    exact hp j
  exact (h.diffuse_diff u x p dis).mp (hx.diff p dis)

