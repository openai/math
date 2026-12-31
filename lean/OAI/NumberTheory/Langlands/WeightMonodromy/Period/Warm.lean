module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Cool

/-!
# The warm comparison

Assume boiling at one magnification. Weaving the looms, in
particular transporting the analytic streak sketch and testing
arbitrary static scratch columns for grading, yields a heat step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Matrix PageMatrix

variable {r : Run}

section
variable {M : ℕ → Type} {s : Studio r M} {x : s.S}

private lemma signs (hx : s.Bare x) (θ) :
    0 ≤ pairing x ((s.book θ).cpos (inc r.C.auxIn)) ∧
      0 ≤ pairing x ((s.book θ).cneg (prj r.C.auxIn)) := by
  have hh : box r.C.auxIn 1 =
      (inc r.C.auxIn * prj r.C.auxIn : Matrix _ _ s.R) := by
    change inc r.C.auxIn * (1 : Matrix r.C.Tags r.C.Tags s.R) * prj r.C.auxIn = _
    rw [Matrix.mul_one]
  rw [(s.book θ).cpos_split (prj_inc _), (s.book θ).cneg_split (prj_inc _), ← hh]
  exact ⟨hx.pos _ Plain.one (by simp [IsIdempotentElem]),
    hx.neg _ Plain.one (by simp [IsIdempotentElem])⟩

private lemma scratch (hx : s.Bare x) (θ)
    (u : (Matrix r.C.Tags r.C.Tags s.R)ˣ) (hu : Plain s.post.proj u.val) :
    0 ≤ pairing x ((s.book θ).cpos (inc r.C.auxIn *
      ((u⁻¹).val * inc (Fin.succEmb _)))) := by
  let v := (u⁻¹).val * inc (Fin.succEmb _)
  let w := prj (Fin.succEmb _) * u.val
  have hv : w * v = 1 := by
    unfold v w
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc u.val, Units.mul_inv,
      Matrix.one_mul, prj_inc]
  have hp : Plain s.post.proj (v * w) :=
    (hu.unit_inv.mul (.inc _)).mul ((Plain.prj _).mul hu)
  have he : IsIdempotentElem (v * w) := idem_of_mul_mul (by rw [Matrix.mul_assoc, hv, Matrix.mul_one])
  have sp : (w * prj (R := s.R) r.C.auxIn) * (inc (R := s.R) r.C.auxIn * v) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (prj _), prj_inc, Matrix.one_mul, hv]
  rw [(s.book θ).cpos_split sp, ← Matrix.mul_assoc, Matrix.mul_assoc _ v]
  exact hx.pos _ hp he

end

set_option backward.isDefEq.respectTransparency.types false in
private lemma thread_matrix {R : Type} [Ring R] (C : Canvas)
    (x : Matrix C.Tags Unit R) (h : x 0 () = 1) :
    inc C.auxTag * x = graph ((cell 0).trans C.auxTag)
      ((Fin.succEmb _).trans C.auxTag) (Matrix.of fun j a => x j.succ a) := by
  have he : x = inc (cell 0) + inc (Fin.succEmb _) * (Matrix.of fun j a => x j.succ a) := by
    ext k ⟨⟩
    refine Fin.cases ?_ (fun j => ?_) k <;>
      simp [inc, cell, Matrix.mul_apply, Matrix.one_apply, h, Ne.symm (Fin.succ_ne_zero _)]
  conv_lhs => rw [he]
  rw [Matrix.mul_add, inc_mul_inc, ← Matrix.mul_assoc, inc_mul_inc]
  rfl

namespace Bay.Story
variable {b : Bay r} (g : b.Story)

abbrev stripe (s : Spool) {I J : Type} (x : Matrix I J r.Stripe) :=
  x.map (g.binder s).stripe

abbrev column (s : Spool) (u : ℕ → ℕ) :=
  g.stripe s (Run.Stripe.column r u)

lemma column_zero (s u) : g.column s u 0 () = 1 := by
  simp [column, stripe, Run.Stripe.column]

lemma column_echo (s u) : g.column s u = (g.ink s).echo u := by
  ext
  simp only [column, stripe, Run.Stripe.column, Ink.echo_apply, map_apply, of_apply,
    map_pow, Binder.stripe_num]

set_option backward.isDefEq.respectTransparency.types false in
private lemma column_split (s u) : Loom.Split (g.column s u) := by
  refine ⟨prj (cell 0), ?_⟩
  rw [prj_mul]
  ext ⟨⟩ ⟨⟩
  simpa [cell] using g.column_zero s u

/-- Auxiliary stencil sketch. Definitionally Loom.stencil. -/
abbrev stencil (x : Matrix r.C.Tags r.C.Tags r.Stripe) :=
  g.stripeGraph r.C.auxIn r.C.auxTag x

def thread (u : ℕ → ℕ) : b.Sketch :=
  fun s θ => (g.book s θ).cpos (inc r.C.auxTag * g.column s u)

variable {o : b.Outing} (h : Streak o.p)

variable {g} {F : b.Fleet} (st : g.Star F.R F.K)

include st in
private lemma families (T : o.Flight) :
    ShowsFamily F.R (fun c : T.B.Path => g.stencil (h.T (T.thread c))) ∧
      ShowsFamily F.R (fun c : T.B.Path => g.thread (h.seq (T.thread c))) := by
  refine ⟨st.stripes r.C.auxIn r.C.auxTag (fun _ _ => nofun)
    (fun _ => rfl) (fun _ => rfl) _ (fun i j => h.basis i (T.x i j)), ?_⟩
  let a : Unit ↪ r.C.I := (cell 0).trans r.C.auxTag
  let d := (Fin.succEmb _).trans r.C.auxTag
  have ha : Apart a d := fun _ j e =>
    (Fin.succ_ne_zero j) (r.C.auxTag.injective e.symm)
  let L (i) (j : T.B.shares i) (_ : r.Radius) :
      Matrix (Fin r.C.m) Unit (AinfC r.P.p) :=
    Matrix.of fun k _ => (h.u i (T.x i j) : AinfC r.P.p) ^ k.succ.val
  convert st.stripes a d ha (fun _ => rfl) (fun _ => rfl) _ L using 1
  funext c s θ
  rw [thread, thread_matrix _ _ (g.column_zero ..)]
  rfl

/-- Boiling and unit assumptions, at the auxiliary mag of the outing. -/
structure Warm (g : b.Story) (o : b.Outing) (h : Streak o.p) (A : ℝ) : Prop where
  left (x) :
    ∀ u : (Matrix r.C.Tags r.C.Tags (g.R o.src))ˣ,
      g.stripe o.src (h.T x) = u.val →
      (Loom.blank r.C (g.book o.src (o.ship x))).BoilsLeft A
        (dilate (Jump.mag o.m) (b.sky o.src))
        (g.stripe o.src (h.P (o.p.point x))) u (g.column o.src (h.seq x))
  right :
    (Loom.blank r.C (g.book o.tgt o.target)).BoilsRight A
      (dilate (Jump.mag o.m) (b.sky o.tgt)) (g.stripe o.tgt (h.P o.p.c))
  src (x) : IsUnit (g.stripe o.src (h.T x))
  broad (x) : IsUnit (g.stripe o.broad (h.T x))

variable [CutRepAPI] [Loom.StepAPI]

include st in
theorem step (hs : g.Sound) (hv : h.Valid) {A : ℝ} (warm : g.Warm o h A)
    (H : Harness r b.Mark) (x) (hx : (g.studio o.broad).Bare x)
    (ht : ∀ z, 0 ≤ pairing x ((g.broadLoom o H z).probe
      ((g.ink o.broad).echo (h.seq z)))) :
    Nonempty (Loom.Step r.C b.S x (g.narrowLoom o H).basic A) := by
  obtain ⟨T, ts, tm⟩ := st.fly o (fun y => g.stencil (h.P y))
    (st.stripe r.C.auxIn r.C.auxTag (fun _ _ => nofun) (fun _ => rfl) (fun _ => rfl)
      o.p.d h.ray hv.analytic)
  obtain ⟨hf, hh⟩ := families h st T
  let srcT c := (warm.src (T.thread c)).unit
  let broadT c := (warm.broad (T.thread c)).unit
  have up c := st.up H T c
  have routes c := Loom.StepAPI.grade (up c)
  let hb i j := o.harbor i (T.x i j)
  have res (c : T.B.Path) := o.resident (T.thread c)
  have broad (c : T.B.Path) := o.broad_resident (T.thread c)
  refine ⟨{
    w := _
    v := _
    D₁ := o.up
    D₂ := o.mid
    D₃ := o.down
    huge₁ := o.up_long
    huge₃ := o.down_long
    B := T.B
    F := T.flow
    u := g.fromLoom T H
    t := g.toLoom o H
    moves := tm H
    level_u := fun _ _ => hs.level _ _
    level_t := fun _ => hs.level _ _
    P := fun c => g.stripe _ (h.P (T.point c))
    Q := g.stripe _ (h.P o.p.c)
    stencil := ts
    T := srcT
    c := fun c => g.column _ (h.seq (T.thread c))
    split_c := fun _ => column_split ..
    thread := hh.internal (s := o.src) F.sound hb res
    filler := hf.internal (s := o.src) F.sound hb res
    L := Jump.mag o.m
    nonneg := (Jump.mag _).property.le
    boils_u := fun _ => warm.left _ _ rfl
    boils_t := warm.right
    test_probe := ?_
    test_ker := ?_
    test_plus := ?_
    test_minus := ?_
    grades := (Loom.StepAPI.grade (st.down o H)).basic
  }⟩
  · intro c
    have e := (routes c).probe (fun _ => g.column _ (h.seq (T.thread c)))
      (g.column _ (h.seq (T.thread c))) (fun _ => column_split ..) (column_split ..)
      ((hh.still c).grades F.sound o.up (broad c) (res c))
    unfold Loom.GradeRel at e
    refine le_trans ?_ (e.le_test x)
    rw [column_echo]
    exact ht _
  · intro c
    have e := (routes c).ker (fun _ => broadT c) (srcT c)
      ((hf.still c).grades F.sound o.up (broad c) (res c))
    unfold Loom.GradeRel at e
    refine le_trans ?_ (e.le_test x)
    exact scratch hx (T.ship c) (broadT c) (.mk (fun _ _ => (g.binder _).proj_stripe _))
  · intro c
    have e := (up c).plus r.C.auxIn
    unfold Loom.GradeRel at e
    exact le_trans (signs hx (T.ship c)).1 (e.le_test x)
  · intro c
    have e := (up c).minus r.C.auxIn
    unfold Loom.GradeRel at e
    exact le_trans (signs hx (T.ship c)).2 (e.le_test x)

variable (b)

def hermOut (p : Portals r) (hp : p.Valid) (m : r.Mast) (i : ℕ) : b.Outing :=
  ⟨_, p.h, hp.h, m, i⟩

variable {b}

theorem Star.herm (st : g.Star F.R F.K) (hs : g.Sound)
    (p : Portals r) (hp : p.Valid) (m : r.Mast)
    (warm : ∀ A : ℝ, 1 ≤ A → ∃ i, g.Warm (hermOut b p hp m i) p.streak A)
    (H : Harness r b.Mark) (x) (hx : g.triptych.first.Bare x)
    (ht : ∀ z, 0 ≤ pairing x (g.triptych.first.probe (p.pens.hShip m z) H (p.pens.h z)
      (g.triptych.first.ink.echo (p.pens.u z)))) :
    0 ≤ pairing (g.triptych.fall .herm x)
      (g.triptych.second.whole (p.pens.hShip' m) H p.pens.h') := by
  refine le_trans ?_ (hs.test_le .herm _ _)
  apply Loom.StepAPI.test r.C
  intro A hA
  obtain ⟨i, hi⟩ := warm A hA
  exact step (o := hermOut b p hp m i) p.streak st hs hp.streak hi H x hx ht

end Bay.Story
end OAI.NumberTheory.Langlands.WeightMonodromy.Period
