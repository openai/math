/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Toll.Reflect

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas Prism
set_option synthInstance.maxSize 4096

lemma HX.Obj.Flag.Via.smul_eq {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
    {X Y : V.Flag} {u : V.Aut} (h : X.Via u.hom Y)
    {f : V.End} (uf : f.Injective) (v : Y.Via f X) :
    u • X = Y := by
  ext1 t
  rw [Flag.smul_eq, Iso.cut_move]
  apply Sub.eq_of_le_of_dim_ge (h t)
  rw [u.dim_image, ← uf.dim_image (Y.cut t)]
  exact Sub.dim_mono (v t)

lemma HX.Obj.Flag.Via.fixed {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
    {X : V.Flag} {u : V.Aut} (h : X.Via u.hom X) :
    u • X = X :=
  h.smul_eq u.injective h

namespace Pas.Board.Covers

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} {S : NSA.Obj.{0}}
variable [HIdx S] [Nonempty S] {b : Board S X}
variable {ok} (h : b.Covers ok)
include h

lemma curtain {f g : Paint S} (hf : Printable G f) (hg : Printable G g)
    (u : X.End) {t v}
    (e : b.mask (toggle (patch g v)) * (u * b.mask (patch f t)) = 0) :
    u.image ((b.stripe f).cut t) ≤ (b.stripe g).cut v := by
  rw [h.stripe hf t,h.stripe hg v]
  have a := congrArg (· * (u * b.mask (patch f t))) (h.mask_add_toggle (patch g v))
  rw [add_mul,e,add_zero,one_mul] at a
  intro s x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  obtain ⟨z,rfl⟩ := Hom.mem_range.mp hy
  rw [← Hom.mul_apply, ← a, Hom.mul_apply]
  exact Hom.mem_range.mpr ⟨_,rfl⟩

omit h in
lemma stripe_order (k : b.Covers (fun _ => True))
    {f g : Paint S} (hf : Printable G f) (hg : Printable G g)
    {P : zMat S} (r : ∀ i j, P i j ≠ 0 → f j ≤ g i) :
    (b.stripe f).Via (b.seat P) (b.stripe g) := by
  intro t
  apply k.curtain hf hg
  unfold mask
  rw [← k.mul trivial trivial, ← k.mul trivial trivial, ← k.zero]
  congr 1
  standardize with r
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases e : P i j = 0
  · simp [e]
  by_cases ht : t ≤ f j
  · simp [le_trans ht (r _ _ e)]
  · simp [ht]


lemma stripe_fixed {f : Paint S} (hf : Printable G f) {u : X.Aut}
    (r : ∀ c, Commute (b.mask c) u.hom) :
    u • b.stripe f = b.stripe f := by
  apply Flag.Via.fixed
  intro t
  apply h.curtain hf hf
  rw [← (r _).eq, ← mul_assoc, h.toggle_mask, zero_mul]
