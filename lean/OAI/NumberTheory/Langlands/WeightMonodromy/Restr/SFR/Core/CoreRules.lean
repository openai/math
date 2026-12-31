module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Rep
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.RepBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Slide
import OAI.NumberTheory.Langlands.Length.LengthBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {A Y : Type} [Fintype A] {C : Ac} [Abel C] [Measured C]
  {P : Slabs C A} {s : Site A Y} {g : ∀ H, Grain Y (P.slab H)}
  {Q : Jets Y P}

namespace Core
variable (R : Core s g Q)
include R

theorem range {w J} (hw : 0 ≤ w) (hJ : s.Fits J) {H} (hH : 0 ≤ H) (a b) :
    ((Q.emit H w J).seg a b).range = g H w J a b :=
  (R.rep hw hJ).range hH a b

private theorem cancel {w J} (hw : 0 ≤ w) (hJ : s.Fits J)
    {Z : Win C} {f g : Mor Z (Q.jet w J)}
    (h : ∀ {H}, 0 ≤ H → f ≫ₐ Q.emit H w J = g ≫ₐ Q.emit H w J) :
    f = g :=
  ((R.rep hw hJ).win_monic le_rfl).cancel.mp (h (R.rep hw hJ).nonneg)

theorem monic {w u J K} (hw : 0 ≤ w) (hwu : w ≤ u) (hJK : J ≤ K) (hK : s.Fits K) (a b : ℝ) :
    ((Q.send w J u K).seg a b).Monic := by
  have r := R.rep hw (hK.down hJK)
  have m : (Q.send w J u K ≫ₐ Q.emit (w*s.L) u K).Monic := by
    rw [R.send hw hwu hJK hK r.nonneg]
    exact r.win_monic le_rfl
  exact (Win.monic_iff _).mp m.of_seq a b

theorem send_self {w J} (hw : 0 ≤ w) (hJ : s.Fits J) : Q.send w J w J = aid _ := by
  apply R.cancel hw hJ
  intro H hH
  rw [R.send hw le_rfl le_rfl hJ hH, Mor.aid_seq]

theorem send_trans {w u r J K L} (hw : 0 ≤ w) (hwu : w ≤ u) (hur : u ≤ r)
    (hJK : J ≤ K) (hKL : K ≤ L) (hL : s.Fits L) :
    Q.send w J u K ≫ₐ Q.send u K r L = Q.send w J r L := by
  apply R.cancel ((hw.trans hwu).trans hur) hL
  intro H hH
  rw [Mor.seq_assoc, R.send (hw.trans hwu) hur hKL hL hH,
    R.send hw hwu hJK (hL.down hKL) hH, R.send hw (hwu.trans hur) (hJK.trans hKL) hL hH]

theorem collision1 {l j J K} (hl : 0 ≤ l) (hlj : l ≤ j)
    (hJ : s.Fits J) (hK : s.Fits K) (hp : s.Pair J K)
    {a b} (hc : b-a ≤ (j-l) * s.ν K) :
    ∃ f : Mor (Q.jet l J a b) (Q.jet j K a b), f.Monic ∧
      ∀ ⦃H⦄, 0 ≤ H → f ≫ₐ (Q.emit H j K).seg a b = (Q.emit H l J).seg a b := by
  have src := R.rep hl hJ
  obtain ⟨f, eq⟩ := (R.rep (hl.trans hlj) hK).factor_seg (fun H => (Q.emit H l J).seg a b)
    (fun hH => (src.range hH a b).le.trans
      ((R.store.grain hH).forward hl hlj hJ hK hp hc))
    (fun hK le => src.pad_seg hK le a b)
  have m := src.monic le_rfl a b
  exact ⟨f, Mor.Monic.of_seq ((eq src.nonneg).symm ▸ m), eq⟩

theorem collision2 {H} (hH : 0 ≤ H) {h j l J K} (hh : 0 < h) (hj : h ≤ j) (hl : h ≤ l)
    (hJ : s.Fits J) (hK : s.Fits K) (hp : s.Pair J K)
    {a b d} (hc : b-a ≤ (l-h) * s.ν K)
    (hd : (j+l-h) * (Real.exp K.right * s.L) ≤ d-a) :
    ((Q.emit H j K).seg a b ≫ₐ (P.slab H).ch a b a d).range ≤
      ((Q.emit H l J).seg a d).range ⊔ ((Q.emit H (j-h) K).seg a d).range := by
  rw [Mor.range_seq, R.range (hh.le.trans hj) hK hH, R.range (hh.le.trans hl) hJ hH,
    R.range (sub_nonneg.mpr hj) hK hH]
  exact (R.store.grain hH).reverse hh hj hl hJ hK hp hc hd

theorem T_add {x y w J} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (hJ : s.Fits J) :
    Q.T x w J ≫ₐ Q.T y w J = Q.T (x+y) w J := by
  apply R.cancel hw hJ
  intro H hH
  have j := Increment.target hy hH
  have i := Increment.target hx j.big
  rw [Mor.seq_assoc, R.T j hw hJ, ← Mor.seq_assoc, R.T i hw hJ, Mor.seq_assoc,
    R.store.trans i j, R.T (i.trans j) hw hJ]

theorem T_right {x w J} (hx : 0 ≤ x) (hr : Right x) (hw : 0 ≤ w) (hJ : s.Fits J) :
    Q.T x w J = aid _ := by
  apply R.cancel hw hJ
  intro H hH
  have i := Increment.target hx hH
  have e := i.sole hr
  rw [Mor.aid_seq, R.T i hw hJ]
  conv => lhs; rhs; arg 4; rw [e]
  exact (R.rep hw hJ).pad hH i.le

theorem T_send {x w u J K} (hx : 0 ≤ x) (hw : 0 ≤ w) (hwu : w ≤ u)
    (hJK : J ≤ K) (hK : s.Fits K) :
    Q.T x w J ≫ₐ Q.send w J u K = Q.send w J u K ≫ₐ Q.T x u K := by
  apply R.cancel (hw.trans hwu) hK
  intro H hH
  have i := Increment.target hx hH
  rw [Mor.seq_assoc, R.send hw hwu hJK hK hH, R.T i hw (hK.down hJK)]
  rw [Mor.seq_assoc, R.T i (hw.trans hwu) hK]
  rw [← R.send hw hwu hJK hK i.big, Mor.seq_assoc]

theorem send_push {w u J K H} (hw : 0 ≤ w) (hwu : w ≤ u) (hJK : J ≤ K)
    (hK : s.Fits K) (hH : 0 ≤ H) (a b) :
    ((Q.emit H u K).seg a b).push ((Q.send w J u K).seg a b).range = g H w J a b := by
  rw [← Mor.range_seq, ← Mor.seg_seq, R.send hw hwu hJK hK hH, R.range hw (hK.down hJK) hH]

theorem T_push {x H K w J} (hx : Increment H K x) (hw : 0 ≤ w) (hJ : s.Fits J) (a b) :
    ((Q.emit K w J).seg a b).push ((Q.T x w J).seg a b).range =
      ((P.shrink H K x).seg a b).push (g H w J a b) := by
  rw [← Mor.range_seq, ← Mor.seg_seq, R.T hx hw hJ, Mor.seg_seq, Mor.range_seq,
    R.range hw hJ hx.big]

theorem emit_monic {w J H} (hw : 0 ≤ w) (hJ : s.Fits J) (h : w*s.L ≤ H) (a b : ℝ) :
    ((Q.emit H w J).seg a b).Monic := by
  exact (R.rep hw hJ).monic h a b

theorem T_iso {x w J} (hx : 0 ≤ x) (hz : s.here x = 0) (hw : 0 ≤ w) (hJ : s.Fits J)
    (a b : ℝ) :
    ((Q.T x w J).seg a b).IsIso := by
  have i := Increment.target hx (R.rep hw hJ).nonneg
  have v : ((Q.T x w J).seg a b).range = ⊤ := by
    apply (R.emit_monic hw hJ le_rfl a b).push_injective
    rw [R.T_push i hw hJ, (R.store.step i).onto hz hw hJ, Mor.push_top, R.range hw hJ i.small]
  apply Measured.faithful.isIso_iff.mpr
  rw [Length.rk, v, Length.sb_top]
  exact ⟨rfl,rfl⟩

variable [Finite Y] [Nonempty Y]

theorem s1 {x i j J} (hx : 0 ≤ x) (hi : 0 ≤ i) (hj : i ≤ j) (hh : i ≤ s.h x) (hJ : s.Fits J)
    {a b} (hab : a ≤ b) (hc : b-a ≤ (s.h x - i) * s.ν J) :
    ((Q.T x j J).seg a b).range ≤ ((Q.send (j-i) J j J).seg a b).range := by
  have hj0 := hi.trans hj
  have step := Increment.target hx (R.rep hj0 hJ).nonneg
  apply (R.emit_monic hj0 hJ le_rfl a b).push_le_push.mp
  rw [R.T_push step hj0 hJ,
    R.send_push (sub_nonneg.mpr hj) (sub_le_self _ hi) le_rfl hJ step.small]
  exact R.store.slide1 step hi hj hh le_rfl hJ hab hc

theorem s2 {x j k J} (hx : 0 ≤ x) (hj : 0 ≤ j) (hJ : s.Fits J)
    {a b} (hab : a ≤ b) (hk : k = j + s.h x + 2*(b-a) / s.ν J) :
    ((Q.send j J k J).seg a b).range ≤ ((Q.T x k J).seg a b).range := by
  have le : j ≤ k := hk.symm ▸ R.store.site.raise hx hab j J
  have step := Increment.target hx (R.rep (hj.trans le) hJ).nonneg
  apply (R.emit_monic (hj.trans le) hJ le_rfl a b).push_le_push.mp
  rw [R.T_push step (hj.trans le) hJ, R.send_push hj le le_rfl hJ step.small]
  exact R.store.slide2 step hj le_rfl hJ hab hk

end Core
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
