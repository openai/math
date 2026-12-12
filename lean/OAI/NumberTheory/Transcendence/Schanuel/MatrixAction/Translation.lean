module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Ultralimit
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Crossing
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Geodesic
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Busemann

/-!
# Realization of cyclic translations

In a room with one old and one young Q register, consider raising
the top temperature of the old one, with the young one held at t.
Upon crossing t, continue in coordinates
(y,d=q-y), raising the top temperature of d. This is a line by
the GHZ crossing property. Importantly this works on the whole
line, without having to describe a young wire with ancient bottom.

Tensor an extra old X register; one may now translate the line by
a gate that adds f(x) to both y,q. All such lines are parallel since
the gate actually fixes our reference line pointwise (at anchor X
of temperature t): below the crossing both additions are free;
above the crossing the translation, in (y,d) coordinates, just
adds to y, for free again.

For s ≤ t compare positions s and t on the translated line for
general X-register state such that adding to old y at temperature s
is free. At s we see a quantum translation, at t a classical
translation (in (y,d) coordinates). Thus the two types of
translation correspond by parallel shift, which preserves distances,
chords and W centers on the parallel set.

-/

@[expose] public noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace MatrixAction

open CAT

/-- Pull back a shift along a line. -/
def shiftLink {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [Space X] [Space Y] [Space Z] [WSpace X] [WSpace Y] [WSpace Z] [CompleteSpace Z]
    (l : CAT.Line Z) (s : ℝ) {f : X → Z} {g : Y → Z}
    (hf : Isometry f) (hg : Isometry g) (wf : WMap f) (wg : WMap g) : Link X Y where
  Rel x y := f x ∈ l.parallel ∧ l.shift s (f x) = g y
  dist_eq h k := by
    rw [← hf.dist_eq, ← hg.dist_eq, ← h.2, ← k.2, l.dist_shift_shift h.1 k.1]
  chord h k t := by
    rw [hf.map_chord, hg.map_chord, ← h.2, ← k.2]
    have hm := l.geoconvex_parallel h.1 k.1 t
    exact ⟨hm, eq_chord
      (by rw [l.dist_shift_shift hm h.1, l.dist_shift_shift h.1 k.1, dist_chord_left])
      (by rw [l.dist_shift_shift hm k.1, l.dist_shift_shift h.1 k.1, dist_chord_right])⟩
  center {a b} h := by
    let u : C(Circle,Z) := ⟨_, wf.continuous.comp a.continuous⟩
    let v : C(Circle,Z) := ⟨_, wg.continuous.comp b.continuous⟩
    rw [wf.map a u (fun _ => rfl), wg.map b v (fun _ => rfl)]
    have hu : ∀ z, u z ∈ l.parallel := fun z => (h z).1
    refine ⟨l.wClosed_parallel _ hu, ?_⟩
    simpa using (l.shift_wCenter (v := v) (t := fun _ => s) hu continuous_const
      (fun z => (h z).2.symm)).symm

namespace Fork

open Circuit Broadcast Late Filter
open scoped Topology

variable (B : Broadcast) (X Q : Type) [Alphabet X] [Alphabet Q] [AddCommGroup Q]

abbrev tailReg : B.Reg := B.old Q ◇ B.young Q
abbrev tripleReg : B.Reg := B.old X ◇ tailReg B Q

/-- Map (y,d) to (y,d+y). -/
def pivot : tailReg B Q ⇝ tailReg B Q :=
  B.keyG (fun y => Equiv.addRight y)

def fork (t u : ℝ) : B.Late (tailReg B Q) :=
  if u ≤ t then B.anc Q u ⊠ B.still (B.ghz Q t t)
  else run (pivot B Q) (B.anc Q t ⊠ B.still (B.ghz Q t u))

lemma fork_down {t u : ℝ} (h : u ≤ t) :
    fork B Q t u = B.anc Q u ⊠ B.still (B.ghz Q t t) := ite_eq_left h

lemma fork_up {t u : ℝ} (h : t ≤ u) :
    fork B Q t u = run (pivot B Q) (B.anc Q t ⊠ B.still (B.ghz Q t u)) := by
  rcases h.eq_or_lt with rfl|h
  · rw [fork_down B Q le_rfl, pivot, B.run_keyG _ le_rfl le_rfl]
  · exact ite_eq_right h.not_ge

lemma jump {s t u : ℝ} (hs : s ≤ t) (hu : t ≤ u) :
    dist (fork B Q t s) (fork B Q t u) ^ 2 = (u-s)^2 * width Q := by
  rw [fork_down B Q hs, fork_up B Q hu]
  have h := (B.lim_anc Q s).pack (B.lim_still (B.ghz Q t t))
  have k := ((B.lim_anc Q t).pack (B.lim_still (B.ghz Q t u))).run (pivot B Q)
  refine tendsto_nhds_unique ((h.dist k).pow 2) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_bottom s] with n hn
  exact (B.dist_cross_sq Q (fun y => Equiv.addRight y)
    (fun p => (Equiv.addLeft p).bijective)
    (hn.trans hs) le_rfl hn hs hu).symm

def branch (t : ℝ) : CAT.Line (B.Late (tailReg B Q)) where
  path := fork B Q t
  speed := √(width Q)
  dist_eq s u := by
    rcases le_total s t with h|h <;> rcases le_total u t with k|k
    · rw [fork_down B Q h, fork_down B Q k, dist_pack_right, B.dist_anc]
    all_goals
      apply (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt (width_nonneg _), Real.dist_eq, sq_abs]
    · rw [jump B Q h k, sub_sq_comm]
    · rw [dist_comm, jump B Q k h]
    · rw [fork_up B Q h, fork_up B Q k, dist_run, dist_pack_left, B.dist_still,
        B.dist_ghz_sq Q h k]
      ring

def rootLine (t : ℝ) : CAT.Line (B.Late (B.old X)) where
  path _ := B.anc X t
  speed := 0
  dist_eq _ _ := by simp

lemma root_shift (t s : ℝ) (x : B.Late (B.old X)) :
    (rootLine B X t).shift s x = x := by
  symm
  apply dist_eq_zero.mp
  rw [CAT.Line.dist_shift]
  exact mul_zero _

def axis (t : ℝ) : CAT.Line (B.Late (tripleReg B X Q)) :=
  (rootLine B X t).pack (branch B Q t)

lemma parallel (x : B.Late (B.old X)) (t s : ℝ) :
    x ⊠ fork B Q t s ∈ (axis B X Q t).parallel := by
  rw [axis,CAT.Line.mem_parallel_pack]
  refine ⟨?_, (branch B Q t).mem_parallel s⟩
  rw [CAT.Line.mem_parallel_iff_return _ zero_lt_one, root_shift, root_shift]

lemma shift (x : B.Late (B.old X)) (t s : ℝ) :
    (axis B X Q t).shift (t-s) (x ⊠ fork B Q t s) = x ⊠ fork B Q t t := by
  rw [axis,CAT.Line.shift_pack,root_shift]
  change x ⊠ (branch B Q t).shift (t-s) (branch B Q t s) = _
  rw [CAT.Line.shift_line, add_sub_cancel]
  rfl

/-! ## Translation acts on the parallel set -/

def yin : ((B.old X ◇ B.young Q) ◇ B.old Q) ⇝ tripleReg B X Q :=
  assocG ⨟ idG ⨷ swapG

def yang : ((B.old X ◇ B.old Q) ◇ B.young Q) ⇝ tripleReg B X Q :=
  assocG ⨟ idG ⨷ pivot B Q

variable {X Q} (f : X → Q)

def translateY : B.old X ◇ B.old Q ⇝ B.old X ◇ B.old Q :=
  B.oldZip X Q ⨟ B.oldPerm (shear f).symm ⨟ invG (B.oldZip X Q)

def translateQ : B.old X ◇ B.young Q ⇝ B.old X ◇ B.young Q :=
  B.keyG (fun p => Equiv.addRight (f p))

def translate : tripleReg B X Q ⇝ tripleReg B X Q :=
  invG assocG ⨟ translateY B f ⨷ idG ⨟ assocG ⨟
    invG (yin B X Q) ⨟ translateQ B f ⨷ idG ⨟ yin B X Q

lemma yang_seq :
    yang B X Q ⨟ translate B f = translateY B f ⨷ idG ⨟ yang B X Q := by
  apply Postcard.ext
  apply Equiv.ext
  rintro ⟨⟨x,y⟩,d⟩
  exact Prod.ext rfl (Prod.ext rfl (add_assoc d y (f x)))

omit [AddCommGroup Q] in
lemma run_yin (x : B.Late (B.old X)) (q : B.Late (B.young Q)) (y : B.Late (B.old Q)) :
    run (yin B X Q) ((x ⊠ q) ⊠ y) = x ⊠ y ⊠ q := by
  rw [yin,run_seq,run_assoc,run_par,run_id,run_swap]

lemma run_yang (x : B.Late (B.old X)) (y : B.Late (B.old Q)) (q : B.Late (B.young Q)) :
    run (yang B X Q) ((x ⊠ y) ⊠ q) = x ⊠ run (pivot B Q) (y ⊠ q) := by
  rw [yang,run_seq,run_assoc,run_par,run_id]

lemma translate_down (x : B.Late (B.old X)) {t s : ℝ} (h : s ≤ t)
    (hy : run (translateY B f) (x ⊠ B.anc Q s) = x ⊠ B.anc Q s) :
    run (translate B f) (x ⊠ fork B Q t s) =
      run (yin B X Q) (run (translateQ B f) (x ⊠ B.still (B.ghz Q t t)) ⊠ B.anc Q s) := by
  rw [fork_down B Q h,translate,run_seq,run_inv_assoc,run_seq,run_par,run_id,hy,
    run_seq,run_assoc,run_seq,←run_yin,run_inv,run_seq,run_par,run_id]

lemma translate_up (x : B.Late (B.old X)) {t u : ℝ} (h : t ≤ u) :
    run (translate B f) (x ⊠ fork B Q t u) =
      run (yang B X Q) (run (translateY B f) (x ⊠ B.anc Q t) ⊠ B.still (B.ghz Q t u)) := by
  rw [fork_up B Q h, ← run_yang, ←run_seq, yang_seq,run_seq,run_par,run_id]

lemma anc_free {t s : ℝ} (h : s ≤ t) :
    run (translateY B f) (B.anc X t ⊠ B.anc Q s) = B.anc X t ⊠ B.anc Q s := by
  have i := (B.lim_anc X t).pack (B.lim_anc Q s)
  refine ((i.run (translateY B f)).congr ?_).unique i
  filter_upwards [eventually_bottom s] with n hn
  have e : (translateY B f).e = byKey (fun p => Equiv.addRight (f p)) :=
    Equiv.ext fun _ => rfl
  rw [e]
  exact B.run_byKey_ghz _ le_rfl hn h

lemma axis_fixed (t : ℝ) :
    (axis B X Q t).map (isometry_run (translate B f)) = axis B X Q t := by
  apply CAT.Line.ext
  intro s
  change run (translate B f) (B.anc X t ⊠ fork B Q t s) = B.anc X t ⊠ fork B Q t s
  rcases le_total s t with h|h
  · rw [translate_down B f _ h (anc_free B f h),translateQ,B.run_keyG _ le_rfl le_rfl,
      run_yin,fork_down B Q h]
  · rw [translate_up B f _ h, anc_free B f le_rfl, run_yang,fork_up B Q h]

lemma translate_shift (x : B.Late (B.old X)) (t s : ℝ) :
    run (translate B f) (x ⊠ fork B Q t s) ∈ (axis B X Q t).parallel ∧
    (axis B X Q t).shift (t-s) (run (translate B f) (x ⊠ fork B Q t s)) =
      run (translate B f) (x ⊠ fork B Q t t) := by
  rw [← axis_fixed B f t,CAT.Line.map_mem_parallel,CAT.Line.shift_map,shift]
  exact ⟨parallel .., rfl⟩

end Fork

namespace Construction

open Circuit ComplexGL Fork

variable (D : Construction) {X Q : Type} [Alphabet X] [Alphabet Q] [AddCommGroup Q]

def eastern (s : ℝ) (a : D.Room X Q) : D.B.Late (tripleReg D.B X Q) :=
  run (yin D.B X Q) (a ⊠ D.B.anc Q s)

def unwind (a : D.A (X × Q)) : D.B.Late (D.B.old X ◇ D.B.old Q) :=
  run (invG (D.B.oldZip X Q)) (D.tr.put a)

lemma unwind_classic (f : X → Q) (x : D.A X) (t : ℝ) :
    D.unwind (run (shear f).symm (x ⊠ D.A.anchor Q t)) =
      run (translateY D.B f) (D.tr.put x ⊠ D.B.anc Q t) := by
  rw [unwind,D.tr.put_run,D.tr.put_pack,D.tr.put_anchor,translateY,run_seq,run_seq]

def western (t : ℝ) (a : D.A (X × Q)) : D.B.Late (tripleReg D.B X Q) :=
  run (yang D.B X Q) (D.unwind a ⊠ D.B.still (D.B.ghz Q t t))

def tie (l t : ℝ) : Link (D.Room X Q) (D.A (X × Q)) :=
  shiftLink (axis D.B X Q t) (t-l) (f := D.eastern l) (g := D.western t)
    ((isometry_run _).comp (isometry_pack_right _))
    ((isometry_run _).comp ((isometry_pack_right _).comp
      ((isometry_run _).comp D.tr.isometry_put)))
    ((PreservesInterpolation.wMap_run _).comp (wMap_snoc _))
    ((PreservesInterpolation.wMap_run _).comp ((wMap_snoc _).comp
      ((PreservesInterpolation.wMap_run _).comp D.tr.wMap_put)))

lemma mask [Fintype Q] [DecidableEq Q]
    {l t : ℝ} (h : l ≤ t) :
    ∃ L : Link (D.Room X Q) (D.A (X × Q)),
    ∀ (x : D.A X) (f : X → Q),
      run (shear f).symm (x ⊠ D.A.anchor Q l) = x ⊠ D.A.anchor Q l →
      L.Rel
        (D.turn (fun a => perm (Equiv.addRight (f a))) (D.screen Q x t))
        (run (shear f).symm (x ⊠ D.A.anchor Q t)) := by
  use D.tie l t
  intro x f hx
  have h' := (D.unwind_classic f x l).symm
  rw [hx,unwind,D.tr.put_pack,D.tr.put_anchor,run_inv] at h'
  rw [turn_perm]
  have ht := translate_shift D.B f (D.tr.put x) t l
  rw [translate_down D.B f _ h h', translate_up D.B f _ (le_refl t)] at ht
  dsimp only [tie,shiftLink,eastern,western]
  rw [unwind_classic]
  exact ht

end Construction
end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel
