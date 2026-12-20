module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Deform
public import OAI.NumberTheory.RankCircuits.XL.Silk.Twist
public import OAI.NumberTheory.RankCircuits.XL.Silk.Torus

/-! # Defect removal via extended Rees -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}
variable {L : Type*} [Field L]
variable {G D : Span L} {ρ : F → L} {b : L} {W : Span F} {k : ℕ}

variable {σ : F ≃+* F} {τ : L ≃+* L} {E : Span F} {w : Twist}

lemma Twist.unit (w : Twist) (r : Box R) (act : ∀ x ∈ R, σ x ∈ R)
    (u : UnitAt R x) : UnitAt R (w.run σ x) := by
  refine ⟨w.ne σ u.ne,w.mem r act u.mem,?_⟩
  simpa [run] using w.mem r act u.inv_mem

namespace Vertical
local notation "B" => torus R t
local notation "V" => tip E t

variable (v : Vertical E t ρ G)
include v

lemma torus_meet (r : Box R) (lo : R ≤ E) (hi : E ≤ B) :
    B ⊓ V = E := by
  rw [show B = adj E t⁻¹ from le_antisymm
    ((r.torus_le (v.box.box_adj _)).mpr
      ⟨lo.trans (le_adj _ _),le_adj E _ v.t_mem,v.box.mem_adj _⟩)
    ((v.box.adj_le (box_torus r t)).mpr ⟨hi,(unit_torus r v.ne).inv_mem⟩)]
  exact v.meet

lemma torus_lace (fresh : Fresh (frac R) t) (lo : R ≤ E) (hi : E ≤ B)
    (h : Lace R n (1 + ⌜x⌝) f)
    (hg : g ∈ E) (nz : ρ g ≠ 0) (e : B * ⌜g⌝ = B * ⌜f⌝) :
    ∃ y, Lace E n (1 + ⌜y⌝) g ∧
      dart E n (1 + ⌜y⌝) g ≤ B * dart R n (1 + ⌜x⌝) f := by
  have r := h.box
  have b := box_torus r t
  have q := v.box
  have u := v.unit (v.le hg) nz
  have l := h.le_frac
  obtain ⟨k,z⟩ := v.clear_t (r.frac_mono q lo (show x ∈ frac R by silk (F := F)))
  obtain ⟨h',d'⟩ := h.extend b (le_torus _ _) (fun i =>
    fresh.flat r.safe_frac.box r r.le_frac
      (by silk (F := F)) (by silk (F := F) [r.safe_frac]))
  let y := x * t ^ k
  have one : 1 ≤ 1 + ⌜y⌝ := by silk (F := F)
  obtain ⟨hB,d⟩ := h'.adjust one
    (by silk (F := F) [(unit_torus r v.ne).pow b k]) e
  have hV := Lace.of_unit v.point.box h.pos one (by silk only [z,v.point]) u
  refine ⟨y,(v.torus_meet r lo hi) ▸ hB.inf hV,?_⟩
  rw [←d',←d]
  exact dart_mono hi

lemma twist (act : ∀ x ∈ E, σ x ∈ E)
    (comm : ∀ x ∈ E, ρ (σ x) = τ (ρ x))
    (w : Twist) (hx : x ∈ E) :
    ρ (w.run σ x) = w.run τ (ρ x) :=
  (w.rel (fun y b => y ∈ E ∧ ρ y = b)
    ⟨v.box.one_mem,v.base.one⟩
    (fun _ _ _ _ f g => ⟨v.box.mul_mem f.1 g.1,by rw [v.base.mul f.1 g.1,f.2,g.2]⟩)
    (fun _ _ f => ⟨act _ f.1,by rw [comm _ f.1,f.2]⟩)
    ⟨hx,rfl⟩).2

/-- Descent: if a twist burns on the special fiber, it unlaces downstairs. -/
theorem unlaces
    (p : Pocket R m) (proper : ¬1 ≤ m)
    (fresh : Fresh (frac R) t) (lo : R ≤ E) (hi : E ≤ adj R t + B * m)
    (unit : UnitAt R (n:F))
    (act : ∀ x ∈ E, σ x ∈ E) (base : ∀ x ∈ B, σ x ∈ B)
    (comm : ∀ x ∈ E, ρ (σ x) = τ (ρ x))
    (burns : Burns G τ n w) : Unlaces R m σ n w := by
  intro x y f h h' bad
  have r := h.box
  have b := box_torus r t
  have l := le_torus R t
  have u := unit_torus r v.ne
  have e : E ≤ B := by silk (F := F) [adj_le_torus R t]
  obtain ⟨z,hz,nz,k,rfl⟩ := v.split (lo h.mem) h.ne
  obtain ⟨_,a,_⟩ := v.torus_lace fresh lo e h hz nz (by silk (F := F) [u.pow b k])
  obtain ⟨g,hg,d⟩ := burns (v.map hz) nz (v.cutPower a nz)
  have shift := v.twist act comm w hz
  have nz' : ρ (w.run σ z) ≠ 0 := by rw [shift]; exact w.ne τ nz
  obtain ⟨_,a',le⟩ := v.torus_lace fresh lo e h' (w.mem v.box act hz) nz'
    (by rw [w.shift]; silk only [b,(w.unit b base u).pow b k])
  have one := v.dart_one a' nz' (by silk only [lo,unit]) hg (d.trans shift.symm)
  silk only [b,u,le,bad,hi,one,fresh.proper_origin r r.le_frac p proper]

end Vertical

end OAI.NumberTheory.RankCircuits.XL.Silk
