/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Modify.Sound
import OAI.NumberTheory.RankCircuits.Tally.NSA

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096
open scoped HX.Sizes

namespace Curve
open Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [H.Rolls] {t : Roof G} {W : Curve C H t.double}
  {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj} {p : HPrime}

open scoped Tally

variable [W.Graded] [W.IsFree]

namespace Cover

variable (a : Cover W X X') (b : Cover W Y Y')

theorem grade_gain {f f' g}
    (h : a.root.Arrow b.root f g) (pass : a.Passes b g f')
    (U : X.Sub) (V : Y.Sub) :
    a.gain U + b.gain V + a.label.rebate b.label f U V ≤
    a.gain (f.stop U V) + b.gain (f.pass U V) + a.root.rebate b.root f U V := by
  have : Legal X' := a.legal_out
  have : Legal Y' := b.legal_out
  unfold gain rebate
  focus_sum +ae
  intro p hp
  have ok := t.only hp
  have s := h.spec ok
  rw [((a.arrow b h pass).spec ok).refund_eq, s.refund_eq_stop,
      red_label, red_label, red_label]
  have k := (pass p ok).grade (b.valid ok).injective
    _ (a.root.red p (f.stop U V)) _ _ (s.pass_le U V)
  have le {A B : (a.hot p).Sub} (h : B ≤ A) : A.leak B = A.dim - B.dim := by
    rw [Sub.leak, inf_of_le_right h]
  rw [le (s.le_stop U V)] at k
  cash only [k,f.dim_stop_pass U V] unfold [gainAt]

omit [W.IsFree] in
theorem mod_root_mark (U : X.Sub)
    (hu : t.h.Mod (a.label.mark U)) :
    t.h.Mod (a.root.mark U) := by
  rw [mark_label] at hu
  rtrop only [hu,a.mod_gain U]

end Cover

instance : W.modified.Graded where
  grade_mark := by
    intro X Y X' Y' a b f f'
    induction a using Cover.ind with | label a =>
    induction b using Cover.ind with | label b =>
    intro h U V hu hv
    obtain ⟨g,hg,hp⟩ := (a.arrow_label b).mp h
    have up := Graded.grade_mark hg U V (a.mod_root_mark U hu) (b.mod_root_mark V hv)
    simp only [Cover.mark_label]
    rtrop -triggers only [up, a.grade_gain b hg hp U V]

namespace Cover

variable (a : Cover W X X')
variable (Q : ∀ p, Portal (a.hot p) (Y' p))
  (hy : Legal Y') (hq : Legal Q)
  (v : ∀ {p}, p ∈ t.primes → (Q p).Valid (G.res t.bar))

abbrev recut : Cover W X Y' :=
  ⟨a.hot,a.root,Q,hy,hq,v⟩

theorem shrink [C.Compact] (i : ∀ p, Y' p ⟶ₕ X' p) (hi : Legal i)
    (h : ∀ p ∈ t.primes, (Q p).Maps (a.way p) (Hom.id _) (i p)) :
    a.label.Shrink (a.recut Q hy hq v).label i := by
  let b := a.recut Q hy hq v
  refine (b.arrow a a.root.arrow_id h).shrink hi ?_
  have : Legal X' := a.legal_out
  have e : a.gain ⊤ - b.gain ⊤ = a.label.fee i ⊤ := by
    unfold gain fee
    focus_sum +ae
    intro p hp
    rw [wear,red_label,(h p (t.only hp)).leak_range (a.valid (t.only hp)) (v (t.only hp))]
    simp [gainAt,b,recut]
  simp only [mark_label]
  have eq : b.root.mark ⊤ = a.root.mark ⊤ := rfl
  simp only [eq]
  rtrop -triggers only [e]

end Cover
end Curve
end OAI.NumberTheory.RankCircuits.Square
