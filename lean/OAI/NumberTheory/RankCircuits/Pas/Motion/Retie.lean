/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Ramp

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX HX.Obj Arena
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}



namespace Port

variable {S A : Type*}

structure Tie (x y : Port S A) (r : Equiv.Perm S) : Prop where
  get (s) : x.get (r s) = y.get s
  put (s a) : x.put (r s) a = r (y.put s a)

lemma exists_tie [Finite S] [Finite A] (x y : Port S A) :
    ∃ r, Tie x y r := by
  cases isEmpty_or_nonempty S
  · exact ⟨1,fun s => isEmptyElim s,fun s => isEmptyElim s⟩
  let a := x.get Classical.ofNonempty
  have : Nonempty A := ⟨a⟩
  let r : {s // y.get s = a} ≃ {s // x.get s = a} :=
    Classical.choice (Finite.card_eq.mp (Nat.eq_of_mul_eq_mul_left
      (Nat.card_pos (α:=A)) (by
      simpa only [Nat.card_prod] using Nat.card_congr ((y.split a).symm.trans (x.split a)))))
  refine ⟨((y.split a).trans (Equiv.prodCongr (Equiv.refl _) r)).trans (x.split a).symm,
    by intro; simp [Port.split], by intro; simp [Port.split]⟩


end Port

variable {S : NSA.Obj.{0}} {m : ℕˢ}

@[internal] def Tether (x y : HP S (HFin m)) (r : HPerm S) : Prop :=
  ★(Port.Tie x y r)

variable {x y : HP S (HFin m)} {r : HPerm S}

lemma tether [f : HFinite S] (x y : HP S (HFin m)) :
    ∃ r, Tether x y r := by standardize with f; exact x.exists_tie y

variable [HIdx S]

lemma Tether.shift (h : Tether x y r) (k : ℤˢ) :
    zRot r * hpShift x (iconst S k) = hpShift y (iconst S k) * zRot r := by
  standardize with h
  ext i j
  obtain ⟨j,rfl⟩ := r.surjective j
  simp [Matrix.mul_apply]
  simp [Port.vary,Port.Fiber,h.get,h.put]


variable {b : Board S V} {d : Dial S V} {Y : V.Flag} {k : ℤˢ}
local notation "πr" => G.res (Q 1000000)

lemma Linen.rotation (hy : Linen b Y) (r : HPerm S) :
    Mist πr (b.rot r • Y) Y :=
  Bye.mist hy.toLoft (by rw [hy.fueled.rot_hom]; exact hy.seat (hy.fueled.ok_rot _))

lemma Tether.move (h : Tether x y r) (hd : b.Tuned d) (hm : Vol m)
    (hk : (k : ℝˢ) ≼ₐ[pasFuel] Igneous.pencilWidth) :
    SemiconjBy (b.rot r)
      (b.move d x (iconst S k)) (b.move d y (iconst S k)) := by
  have hx := Ready.const hm x hk
  have hy := Ready.const hm y hk
  have ok := hd.ok_rot r
  have knot := hd.fits ok hx.node_raw hy.node_raw (by
    standardize with h
    intro i j hij; simp at hij; subst j; simp [h.get])
  have kfit : Fits (zRot r) (drive • iconst S k) (drive • iconst S k) := by
    standardize; intro; intros; rfl
  apply Iso.hom_injective
  rw [Iso.hom_mul,Iso.hom_mul,hd.rot_hom]
  refine (hd.fits ok hx.loads.driven hy.loads.driven kfit).mul_right
    (((Board.semi_hom_inv knot).mul_right ?_).mul_right knot)
  unfold SemiconjBy
  rw [hd.toFueled.shift_seat hx.neg,hd.toFueled.shift_seat hy.neg,
    ← hd.mul ok hx.neg.matrix,← hd.mul hy.neg.matrix ok,
    show -iconst S k = iconst S (-k) by standardize; rfl,
    h.shift]


lemma Mist.nd {X X' Y Y' : V.Flag} {z : G.R} (h : Mist z X X') (k : Mist z Y Y') :
    X.nd Y =ₐ[z] X'.nd Y' := by
  have l {X X' : V.Flag} (h : Mist z X X') (Y : V.Flag) :
      X.nd Y =ₐ[z] X'.nd Y := by
    trop only [h,h.symm,X.unitPt.d_triangle X'.unitPt Y.unitPt,X'.unitPt.d_triangle X.unitPt Y.unitPt]
  apply (l h Y).trans
  unfold Flag.nd
  rw [Pt.d_comm, Pt.d_comm _ Y'.unitPt]
  exact l k X'

lemma Mist.swapped (hy : Linen b Y) (r : HPerm S) {a c} (h : SemiconjBy (b.rot r) a c) :
    Mist πr (b.rot r • a • Y) (c • Y) := by
  rw [← mul_smul,h.eq,mul_smul]
  exact (hy.rotation r).smul c

lemma retie_nd (hd : b.Tuned d) (hy : Linen b Y) (hm : Vol m)
    (x y : HP S (HFin m)) (hk : (k : ℝˢ) ≼ₐ[pasFuel] Igneous.pencilWidth) :
    (b.move d x (iconst S k) • Y).nd Y =ₐ[πr] (b.move d y (iconst S k) • Y).nd Y := by
  obtain ⟨r,h⟩ := tether x y
  rw [← nd_smul _ _ (b.rot r)]
  exact (Mist.swapped hy r (h.move hd hm hk)).nd (hy.rotation r)
