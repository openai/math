module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.LongView

/-! # Transfer wire laws to the pool -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

open Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {P : Pool W.Live} {d : Model k P}
variable {F : W.Frame d} {s : Scores A d.R}

namespace Good

variable (h : F.Good s)
include h

private abbrev Pres (F : W.Frame d) (s : Scores A d.R) (w : P.Word) :=
  W.score.Pres s (W.size w.obj)⁻¹ (F.put w)

private theorem onWord {m : d.R → Prop}
    (k : ∀ w, Pres F s w → ∀ f,
      m (F.put w f)) :
    ∀ x, m x := by
  intro x
  obtain ⟨w,f,rfl⟩ := h.toSound.cover x
  exact k w (h.pres _) f

private theorem onWord₂ {m : d.R → d.R → Prop}
    (k : ∀ w, Pres F s w → ∀ f g,
      m (F.put w f) (F.put w g)) :
    ∀ x y, m x y := by
  intro x y
  obtain ⟨w,f,g,rfl,rfl⟩ := h.toSound.cover2 x y
  exact k w (h.pres _) f g

private theorem onRat {m : d.R → Prop}
    (k : ∀ w, Pres F s w → ∀ f,
      W.score.rat f → m (F.put w f)) :
    ∀ x, s.rat x → m x := by
  intro x hx
  obtain ⟨w,f,rfl⟩ := h.toSound.cover x
  have e := h.pres w
  exact k w e f (e.rat_iff.mp hx)

private theorem onRat₂ {m : d.R → d.R → Prop}
    (k : ∀ w, Pres F s w → ∀ f g,
      W.score.rat f → W.score.rat g → m (F.put w f) (F.put w g)) :
    ∀ x y, s.rat x → s.rat y → m x y := by
  intro x y hx hy
  obtain ⟨w,f,g,rfl,rfl⟩ := h.toSound.cover2 x y
  have e := h.pres w
  exact k w e f g (e.rat_iff.mp hx) (e.rat_iff.mp hy)

private theorem onStrictAt {p : A.Pt} {m : d.R → Prop}
    (k : ∀ w, Pres F s w → ∀ f,
      W.score.StrictAt p f → m (F.put w f)) :
    ∀ x, s.StrictAt p x → m x := by
  intro x hx
  obtain ⟨w,f,rfl⟩ := h.toSound.cover x
  have e := h.pres w
  exact k w e f (e.strictAt_iff.mp hx)

private theorem onStrictAt₂ {p : A.Pt} {m : d.R → d.R → Prop}
    (k : ∀ w, Pres F s w → ∀ f g,
      W.score.StrictAt p f → W.score.StrictAt p g → m (F.put w f) (F.put w g)) :
    ∀ x y, s.StrictAt p x → s.StrictAt p y → m x y := by
  intro x y hx hy
  obtain ⟨w,f,g,rfl,rfl⟩ := h.toSound.cover2 x y
  have e := h.pres w
  exact k w e f g (e.strictAt_iff.mp hx) (e.strictAt_iff.mp hy)

private theorem onClear {m : d.R → Prop}
    (k : ∀ w, Pres F s w → ∀ f,
      W.score.Clear f → m (F.put w f)) :
    ∀ x, s.Clear x → m x := by
  intro x hx
  obtain ⟨w,f,rfl⟩ := h.toSound.cover x
  have e := h.pres w
  exact k w e f (e.clear_iff.mp hx)

private theorem onStrict {m : d.R → Prop}
    (k : ∀ w, Pres F s w → ∀ f,
      W.score.Strict f → m (F.put w f)) :
    ∀ x, s.Strict x → m x := by
  intro x hx
  obtain ⟨w,f,rfl⟩ := h.toSound.cover x
  have e := h.pres w
  exact k w e f (e.strict_iff.mp hx)


variable [W.Laws]

theorem laws : s.Laws where
  rank_nonneg := h.onWord fun _ e _ => by
    rw [e.rank]
    exact mul_nonneg (W.score.rank_nonneg _) e.pos.le
  rank_eq_zero := @(h.onWord fun w e _ => by
    rw [e.rank, mul_eq_zero, or_iff_left e.pos.ne', W.score.rank_eq_zero, ← h.toSound.zero w,
      (h.inj w).eq_iff])
  rank_neg := h.onWord fun _ e _ => by
    rw [← h.toSound.neg, e.rank, e.rank, W.score.rank_neg]
  rank_add := h.onWord₂ fun _ e _ _ => by
    rw [← h.add, e.rank, e.rank, e.rank, ← add_mul, mul_le_mul_iff_left₀ e.pos]
    exact W.score.rank_add ..
  clear_zero := by
    obtain ⟨w,-⟩ := P.exists_word ∅
    rw [← h.toSound.zero w]
    exact (h.pres _).clear W.score.clear_zero
  rat_neg := @(h.onRat fun _ e _ hf => by
    rw [← h.toSound.neg]
    exact e.rat (W.score.rat_neg hf))
  rat_add := @(h.onRat₂ fun _ e _ _ hf hg => by
    rw [← h.add]
    exact e.rat (W.score.rat_add hf hg))
  height_nonneg := @(h.onRat fun _ e _ hf => by
    rw [e.height hf]
    exact mul_nonneg (W.score.height_nonneg hf) e.pos.le)
  height_neg := @(h.onRat fun _ e _ hf => by
    rw [← h.toSound.neg, e.height (W.score.rat_neg hf), e.height hf, W.score.height_neg hf])
  height_add := @(h.onRat₂ fun _ e _ _ hf hg => by
    rw [← h.add, e.height (W.score.rat_add hf hg), e.height hf, e.height hg, ← add_mul,
      mul_le_mul_iff_left₀ e.pos]
    exact W.score.height_add hf hg)
  depth_zero p := by
    obtain ⟨w,-⟩ := P.exists_word ∅
    rw [← h.toSound.zero w, (h.pres w).depth _ W.score.clear_zero.rat, W.score.depth_zero]
  depth_neg p := @(h.onRat fun _ e _ hf => by
    rw [← h.toSound.neg, e.depth p (W.score.rat_neg hf), e.depth p hf, W.score.depth_neg p hf])
  depth_add p := @(h.onRat₂ fun _ e _ _ hf hg => by
    rw [← h.add, e.depth p (W.score.rat_add hf hg), e.depth p hf, e.depth p hg]
    exact W.score.depth_add p hf hg)
  clear_strict := @(h.onClear fun _ e _ hf => e.strict (W.score.clear_strict hf))
  tan_clear p := @(h.onClear fun _ e _ hf => by rw [e.tan (hf.strictAt p), W.score.tan_clear p hf])
  clear_tan {p} := @(h.onStrictAt fun _ e _ hf => by rw [e.tan hf]; exact e.clear (W.score.clear_tan hf))
  tan_add {p} := @(h.onStrictAt₂ fun _ e _ _ hf hg => by
    rw [← h.add, e.tan (hf.add hg), e.tan hf, e.tan hg, W.score.tan_add hf hg, h.add])
  rank_tan {p} := @(h.onStrictAt fun _ e _ hf => by rw [e.tan hf, e.rank, W.score.rank_tan hf, e.q _ hf])
  q_nonneg {p} t := @(h.onStrictAt fun _ e _ hf => by
    rw [e.q _ hf]; exact mul_nonneg (W.score.q_nonneg t hf) e.pos.le)
  q_mono {p t u} := @(h.onStrictAt fun _ e _ hf => by
    rw [e.q _ hf, e.q _ hf, mul_le_mul_iff_left₀ e.pos]
    exact W.score.q_mono hf)
  q_le {p} t := @(h.onStrictAt fun _ e _ hf => by
    rw [e.q _ hf, e.rank, mul_le_mul_iff_left₀ e.pos]
    exact W.score.q_le t hf)
  q_neg {p} t := @(h.onStrictAt fun _ e _ hf => by
    rw [← h.toSound.neg, e.q _ hf.neg, e.q _ hf, W.score.q_neg _ hf])
  q_add {p} t := @(h.onStrictAt₂ fun _ e _ _ hf hg => by
    rw [← h.add, e.q _ (hf.add hg), e.q _ hf, e.q _ hg, ← add_mul, mul_le_mul_iff_left₀ e.pos]
    exact W.score.q_add t hf hg)
  q_zero_iff {p t} := @(h.onStrictAt fun _ e _ hf => by
    rw [e.q _ hf, mul_eq_zero, or_iff_left e.pos.ne', e.depth p hf.rat]
    exact W.score.q_zero_iff hf)
  q_of_nonpos {p t} := @(h.onStrictAt fun _ e _ hf ht => by
    rw [e.q _ hf, e.q _ hf, W.score.q_of_nonpos hf ht])
  rat_tr z := @(h.onRat fun _ e _ hf => by rw [e.tr _ hf]; exact e.rat (W.score.rat_tr z hf))
  rank_tr z := @(h.onRat fun _ e _ hf => by rw [e.tr _ hf, e.rank, W.score.rank_tr _ hf, e.rank])
  height_tr z := @(h.onRat fun _ e _ hf => by
    rw [e.tr _ hf, e.height (W.score.rat_tr z hf), W.score.height_tr z hf, e.height hf, mul_assoc])
  depth_tr p z := @(h.onRat fun _ e _ hf => by
    rw [e.tr _ hf, e.depth p (W.score.rat_tr z hf), W.score.depth_tr p z hf, e.depth _ hf])
  tr_one := @(h.onRat fun _ e _ hf => by rw [e.tr _ hf, W.score.tr_one hf])
  tr_mul z w := @(h.onRat fun _ e _ hf => by
    rw [e.tr _ hf, e.tr _ hf, e.tr _ (W.score.rat_tr z hf), W.score.tr_mul _ _ hf])
  tr_add z := @(h.onRat₂ fun _ e _ _ hf hg => by
    rw [← h.add, e.tr _ (W.score.rat_add hf hg), W.score.tr_add z hf hg, e.tr _ hf, e.tr _ hg,
      h.add])
  tr_clear z := @(h.onClear fun _ e _ hf => by rw [e.tr _ hf.rat, W.score.tr_clear _ hf])
  tan_tr p z := @(h.onStrictAt fun _ e _ hf => by
    rw [e.tr _ hf.rat, e.tan hf.tr, W.score.tan_tr p z hf, e.tan hf])
  q_tr p z t := @(h.onStrictAt fun _ e _ hf => by
    rw [e.tr _ hf.rat, e.q _ hf.tr, W.score.q_tr p z t hf, e.q _ hf])
  tendsto_tr := @(h.onRat fun w e _ hf => by
    simp_rw [e.tr _ hf, ← h.toSound.sub, e.rank]
    simpa using (W.score.tendsto_tr hf).mul_const (W.size w.obj)⁻¹)
  continuous_q0 := @(h.onStrict fun _ e _ hf => by
    simp_rw [e.q _ (hf.strictAt _)]
    exact (W.score.continuous_q0 hf).mul continuous_const)
  continuous_q := @(h.onStrict fun _ e _ hf => by
    simp_rw [e.q _ (hf.strictAt _)]
    exact (W.score.continuous_q hf).mul continuous_const)

private theorem combo' : s.Combo s s (fun f g => g * f) where
  rat := @(h.onRat₂ fun _ e _ _ hf hg => by
    rw [← h.seq]
    exact e.rat (W.seq.rat hf hg))
  rank_left := h.onWord₂ fun _ e _ _ => by
    rw [← h.seq, e.rank, e.rank, mul_le_mul_iff_left₀ e.pos]
    exact W.seq.rank_left ..
  rank_right := h.onWord₂ fun _ e _ _ => by
    rw [← h.seq, e.rank, e.rank, mul_le_mul_iff_left₀ e.pos]
    exact W.seq.rank_right ..
  height := @(h.onRat₂ fun _ e _ _ hf hg => by
    rw [← h.seq, e.height (W.seq.rat hf hg), e.height hf, e.height hg, ← add_mul,
      mul_le_mul_iff_left₀ e.pos]
    exact W.seq.height hf hg)
  depth p := @(h.onRat₂ fun _ e _ _ hf hg => by
    rw [← h.seq, e.depth p (W.seq.rat hf hg), e.depth p hf, e.depth p hg]
    exact W.seq.depth p hf hg)
  tr z := @(h.onRat₂ fun _ e _ _ hf hg => by
    rw [← h.seq, e.tr z (W.seq.rat hf hg), e.tr z hf, e.tr z hg, W.seq.tr z hf hg, h.seq])
  tan {p} := @(h.onStrictAt₂ fun _ e _ _ hf hg => by
    rw [← h.seq, e.tan (W.seq.strictAt hf hg), e.tan hf, e.tan hg, W.seq.tan hf hg, h.seq])
  q_left {p} t := @(h.onStrictAt₂ fun _ e _ _ hf hg => by
    rw [← h.seq, e.q _ (W.seq.strictAt hf hg), e.q _ hf, mul_le_mul_iff_left₀ e.pos]
    exact W.seq.q_left t hf hg)
  q_right {p} t := @(h.onStrictAt₂ fun _ e _ _ hf hg => by
    rw [← h.seq, e.q _ (W.seq.strictAt hf hg), e.q _ hg, mul_le_mul_iff_left₀ e.pos]
    exact W.seq.q_right t hf hg)

private theorem inv {w : P.Word} (i : IsoA w.obj w.obj) :
    s.Inverse s (F.put w i.hom) (F.put w i.inv) := by
  have e := h.pres w
  have I := W.inverse i
  refine
    { rat := by rw [e.rat_iff, e.rat_iff]; exact I.rat
      height := ?_
      strictAt := ?_
      pole := ?_ }
  · rw [e.rat_iff]
    intro hf
    rw [e.height (I.rat hf), e.height hf, I.height hf]
  · intro p
    rw [e.strictAt_iff, e.strictAt_iff, e.rank]
    intro hf
    rw [e.q _ hf, I.strictAt hf, mul_left_inj' e.pos.ne']
  · intro p t
    rw [e.strictAt_iff]
    intro hf ht
    rw [e.depth _ (I.rat hf.rat), I.pole hf ht]
    simp_rw [e.q _ hf, e.rank, ← sub_mul, ← mul_assoc, mul_left_inj' e.pos.ne']

theorem play : s.Play d where
  toLaws := h.laws
  mul := h.combo'.swap
  inverse := @(h.onWord₂ fun w _ f g h₁ h₂ => by
    rw [← h.seq, ← h.aid w, (h.inj w).eq_iff] at h₁ h₂
    exact h.inv ⟨f,g,h₂,h₁⟩)
  clear_algebraMap a := by
    obtain ⟨w,-⟩ := P.exists_word ∅
    rw [← h.scalar w]
    exact (h.pres w).clear (W.clear_scalar a _)
  rank_one := by
    obtain ⟨w,-⟩ := P.exists_word ∅
    rw [← h.aid w, (h.pres w).rank]
    exact mul_inv_cancel₀ (word_pos w).ne'
  pres_move p :=
    h.pres_global _ _ fun w =>
      (h.pres (w.move p)).adjust rfl (fun _ => (h.move w p _).symm)
  inv_word {x I} hx hr := by
    obtain ⟨w,rfl⟩ := P.exists_word I
    obtain ⟨f,rfl⟩ := h.exists_put w hx
    rw [(h.pres w).rank, ← div_eq_mul_inv, div_eq_one_iff_eq (word_pos w).ne'] at hr
    obtain ⟨i,rfl⟩ := W.rank_full hr hr
    exact ⟨_, h.mem w i.inv, by rw [← h.seq, i.inv_hom, h.aid], by rw [← h.seq, i.hom_inv, h.aid]⟩
  tan_word {p x I} hs hx := by
    obtain ⟨w,rfl⟩ := P.exists_word I
    obtain ⟨f,rfl⟩ := h.exists_put w hx
    rw [(h.pres w).tan ((h.pres w).strictAt_iff.mp hs)]
    exact h.mem ..
  tr_word z {x I} hr hx := by
    obtain ⟨w,rfl⟩ := P.exists_word I
    obtain ⟨f,rfl⟩ := h.exists_put w hx
    rw [(h.pres w).tr _ ((h.pres w).rat_iff.mp hr)]
    exact h.mem ..
  tensorPair {x y I J} hx hy hd := by
    obtain ⟨u,rfl⟩ := P.exists_word I
    obtain ⟨v,rfl⟩ := P.exists_word J
    obtain ⟨f,rfl⟩ := h.exists_put u hx
    obtain ⟨g,rfl⟩ := h.exists_put v hy
    have a := h.pres u
    have b := h.pres v
    have e := h.pres (u.pair v hd)
    have i := W.tensorPair f g
    have c := h.combo'.swap
    have size : (W.size (u.pair v hd).obj)⁻¹ = (W.size u.obj)⁻¹ * (W.size v.obj)⁻¹ :=
      (congrArg Inv.inv (W.size_tensor _ _)).trans (mul_inv ..)
    constructor
    · rw [← h.pair _ _ hd, e.rank, i.rank, size, a.rank, b.rank]
      exact mul_mul_mul_comm ..
    · intro p hf hg
      have k := c.rat hf hg
      rw [← h.pair _ _ hd, e.rat_iff] at k
      rw [a.rat_iff] at hf
      rw [b.rat_iff] at hg
      rw [a.depth p hf, b.depth p hg, ← h.pair _ _ hd, e.depth p k]
      exact i.depth p hf hg
    · intro p n m hf hg hn hm
      have k := c.strictAt hf hg
      rw [← h.pair _ _ hd, e.strictAt_iff] at k
      rw [a.strictAt_iff] at hf
      rw [b.strictAt_iff] at hg
      rw [a.q _ hf, b.q _ hg, mul_mul_mul_comm, ← size, ← h.pair _ _ hd, e.q _ k,
        mul_le_mul_iff_left₀ e.pos]
      exact i.q hf hg hn hm
