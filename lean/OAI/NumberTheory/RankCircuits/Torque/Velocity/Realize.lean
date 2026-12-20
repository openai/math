module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Tangent

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

open Arena Growth NSA St
variable {g : Scale} {A : Arena g} {V : A.Obj}


lemma UnitSeg.cast {t} (h : UnitSeg t) (g : Scale) :
    0 ≤ g.ofReal t ∧ g.ofReal t ≤ 1 := by
  unfold UnitSeg at h
  shadow_part g.R at h
  exact h

namespace Focus.Tang
variable {C : Focus V} {X Y : V.Pt} {x y : C.Tang}

private lemma Seen.eq_of {X Y : V.Pt} (h : x.Seen X) (k : y.Seen Y) (e : X = Y) : x = y :=
  h.unique (e ▸ k)

private lemma folded (x y : C.Tang) {t} (ht : UnitSeg t) :
    fold (t-1/2) (x.segment y t) (x.segment y (1-t)) =
      (x ⊓ y).segment (x ⊔ y) t := by
  have h := x.rep.segment y.rep t
  have h' := x.rep.segment y.rep (1-t)
  have k := (x.rep.inf y.rep).segment (x.rep.sup y.rep) t
  have a := ht.cast g
  have b := ht.compl.cast g
  rw [St.cast_sub, St.cast_one] at h' b
  unfold fold
  split
  next w =>
    shadow_part g.R at w
    apply (h.inf h').eq_of k
    flat x.out y.out with u v
    simp only [max_eq_left a.1, min_eq_left a.2, max_eq_left b.1, min_eq_left b.2]
    rcases le_total u v with m | m
    · rw [min_eq_left m,max_eq_right m]
      cash only [m,w]
    · rw [min_eq_right m,max_eq_left m]
      cash only [m,w]
  next w =>
    shadow_part g.R at w
    apply (h.sup h').eq_of k
    flat x.out y.out with u v
    simp only [max_eq_left a.1, min_eq_left a.2, max_eq_left b.1, min_eq_left b.2]
    rcases le_total u v with m | m
    · rw [min_eq_left m,max_eq_right m]
      cash only [m,w]
    · rw [min_eq_right m,max_eq_left m]
      cash only [m,w]


private lemma taylor (x y : C.Tang) (c : ℝ) :
    |(x.translate c ⊔ y).square y - (x ⊔ y).square y -
      2*c*((x ⊔ y).trace - y.trace)| ≤ c^2 := by
  have h := x.rep.sup y.rep
  shadow_part g.R [((x.rep.translate c).sup y.rep).sq y.rep, h.sq y.rep, h.diff y.rep]
  apply AlmostLE.of_le
  apply abs_le.mpr
  constructor <;> flat (mass := C.mass) x.out y.out
  · cash
  · cash


private lemma tight (x y : C.Tang) (ε : ℝ) (h : 0 < ε) :
    ∃ T : ℝ, ∀ t ≥ T, (x.translate (-t) ⊔ y).square y ≤ ε := by
  let r := Real.sqrt ε
  have rp : 0 < r := Real.sqrt_pos.2 h
  have req : r^2 = ε := Real.sq_sqrt h.le
  shadow_part g.R at rp
  shadow_part g.R at req
  obtain ⟨a,pa,ma,tail⟩ := (x.rep.ui₂ y.rep).pos.cut rp (by trop)
  obtain ⟨b,hb⟩ := bdd_by_real ma
  change |a| ≤ g.ofReal b at hb
  refine ⟨b,fun t ht => ?_⟩
  shadow_part g.R at ht
  shadow_part g.R [((x.rep.translate (-t)).sup y.rep).sq y.rep]
  apply AlmostLE.of_le
  rw [← Pt.tail_eq, St.cast_neg, ← req]
  apply pow_le_pow_left₀ (by trop)
  exact (x.out.tail_mono _ _ _ le_rfl le_rfl (by trop)).trans tail


private theorem promote {a b : g.R} (e : a = b) : a =ₐ[2] b := by rw [e]; exact .refl _

instance : Kit C.Tang where
  D := square
  seg := segment
  shift := translate
  tr := trace
  D_nn _ _ := sq_nonneg _
  D_zero {x y} := by
    rw [x.rep.eq y.rep]
    shadow_part g.R [x.rep.sq y.rep]
    trop
  D_sym x y := by
    shadow_part g.R [x.rep.sq y.rep, y.rep.sq x.rep]
    apply promote
    rw [x.out.d_comm]
  cat x y z {t} ht := by
    shadow_part g.R [(x.rep.segment y.rep t).sq z.rep, x.rep.sq z.rep, y.rep.sq z.rep,
      x.rep.sq y.rep]
    apply AlmostLE.of_le
    exact Pt.d_seg_sq _ _ _ (ht.cast g).1 (ht.cast g).2
  D_seg x y {s t} hs ht := by
    shadow_part g.R [(x.rep.segment y.rep s).sq (x.rep.segment y.rep t), x.rep.sq y.rep]
    apply promote
    rw [Pt.d_seg_same _ _ (hs.cast g).1 (hs.cast g).2 (ht.cast g).1 (ht.cast g).2,
      mul_pow, sq_abs]
  seg_mono {x y u v t} _ h k := by
    obtain ⟨_,_,p,p',m⟩ := reps_le h
    obtain ⟨_,_,q,q',l⟩ := reps_le k
    exact (p.segment q t).mono (p'.segment q' t) (Pt.seg_mono m l _)
  sorting x y u v := by
    shadow_part g.R [(x.rep.inf y.rep).sq (u.rep.inf v.rep),
      (x.rep.sup y.rep).sq (u.rep.sup v.rep), x.rep.sq u.rep, y.rep.sq v.rep]
    exact AlmostLE.of_le (Pt.d_sort ..)
  D_top x y := by
    have h := x.rep.sup y.rep
    shadow_part g.R [x.rep.sq h, h.sq y.rep, x.rep.sq y.rep]
    apply promote
    flat x.out y.out
    cash
  D_bot x y := by
    have h := x.rep.inf y.rep
    shadow_part g.R [x.rep.sq h, h.sq y.rep, x.rep.sq y.rep]
    apply promote
    flat x.out y.out
    cash
  D_sort x y := by
    shadow_part g.R [(x.rep.inf y.rep).sq (x.rep.sup y.rep), x.rep.sq y.rep]
    apply promote
    flat x.out y.out
    cash
  fold_seg x y := by apply folded
  D_shift x y c := by
    shadow_part g.R [(x.rep.translate c).sq y.rep, x.rep.sq y.rep, x.rep.diff y.rep]
    apply promote
    rw [Pt.d_shift_sq,C.mass,mul_one]
  tr_shift x c := by
    shadow_part g.R [(x.rep.translate c).trace, x.rep.trace]
    rw [Pt.tr_shift,C.mass,mul_one]
    trop
  tr_zero := by
    shadow_part g.R [(seen_zero C).trace]
    trop
  tr_strict {x y} h := by
    have l := (x.rep.le_owe y.rep).mp h.le
    have n := (y.rep.le_owe x.rep).not.mp h.not_ge
    shadow_part g.R [x.rep.trace,y.rep.trace]
    have t := x.out.owe_neg y.out 0
    rw [neg_zero, zero_mul] at t
    trop
  D_taylor := by apply taylor
  D_tail := by apply tight

lemma Seen.seg (h : x.Seen X) (k : y.Seen Y) (t : ℝ) :
    (Kit.seg x y t).Seen (X.seg Y (g.ofReal t)) :=
  h.segment k t

lemma Seen.shift (h : x.Seen X) (c : ℝ) :
    (Kit.shift x c).Seen (X.shift (g.ofReal c)) :=
  h.translate c

lemma Seen.D (h : x.Seen X) (k : y.Seen Y) :
    HasSt (X.d Y ^ 2) (Kit.D x y) := h.sq k

lemma Seen.tr (h : x.Seen X) :
    HasSt (X.tr - C.center.tr) (Kit.tr x) := h.trace

lemma Seen.owe (h : x.Seen X) (k : y.Seen Y) (c : ℝ) :
    HasSt (X.owe Y (g.ofReal c)) (Kit.tr (Kit.shift x c ⊔ y) - Kit.tr y) :=
  ((h.shift c).sup k).diff k

lemma Seen.tail (h : x.Seen X) (k : y.Seen Y) (c : ℝ) :
    HasSt (X.tail Y (g.ofReal c) ^ 2) (Kit.D (Kit.shift x c ⊔ y) y) :=
  ((h.shift c).sup k).D k

end Focus.Tang
end OAI.NumberTheory.RankCircuits.Velo
