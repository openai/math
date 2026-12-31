module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Mic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Pivot

/-!
# Recovering passive coordinates

We arrange matched sharp rows at critical sides; across a family, the
differences of rows are purely passive. For a fixed orbit block,
these differences span a conjugate of the identity difference space
`span {row i - row 1 : i ∈ I}`. Use a basis of this difference space
to solve within the block. Then vary the family to span all passive
coordinates.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands

open Word Submodule Module NumberField

variable {G E K L ι : Type} [Group G] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Fintype ι]

variable {S : Script G E}

namespace Voice

/-- Choices of shifts, directions and prescriptions. -/
structure Echo (V : Voice S K ι) (d k : ℕ) where
  /-- Transported coordinates on inner difference space. -/
  coords : S.I → Fin d → K
  P (g : G) : Pivot K (Fin d) V.v
  eq (g i) : (P g).put (coords i) = V.diff g i
  /-- Inner frame of augmented differences (critical shifts). -/
  shift : Lines d → S.I
  inner : ApproxBasis (fun j ↦ withOne (coords (shift j))) k
  /-- Outer frame: basis of passive space. -/
  anchor : V.v → G × S.I
  outer : ApproxBasis (fun j ↦ V.diff (anchor j).1 (anchor j).2) k
  /-- Full frame for high rows. -/
  label : ι → G
  high : ApproxBasis (V.row ∘ label) k

variable {V : Voice S K ι} {d k : ℕ}

def Echo.mono (A : V.Echo d k) {k'} (le : k ≤ k') : V.Echo d k' :=
  { A with inner := A.inner.mono le, outer := A.outer.mono le, high := A.high.mono le }

omit [LocalFld K] [IsUltrametricDist K] in
private theorem with_span {Z : Type} (f : Z → Fin d → K)
    (h : span K (Set.range f) = ⊤) (z : Z) (hz : f z = 0) :
    span K (Set.range (withOne ∘ f)) = ⊤ := by
  let W := span K (Set.range (withOne ∘ f))
  have hw i : withOne (f i) ∈ W := subset_span ⟨i,rfl⟩
  let L : (Fin d → K) →ₗ[K] (Lines d → K) :=
    LinearMap.pi fun | none => 0 | some j => LinearMap.proj j
  have le : ⊤ ≤ W.comap L := by
    rw [← h]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change L (f i) ∈ W
    have : L (f i) = withOne (f i) - withOne (f z) := by
      funext j; cases j <;> simp [L, withOne, hz]
    rw [this]
    exact W.sub_mem (hw _) (hw _)
  apply top_unique
  intro x _
  have : x = x none • withOne (f z) + L (x ∘ some) := by
    funext j; cases j <;> simp [L, withOne, hz]
  rw [this]
  exact W.add_mem (W.smul_mem _ (hw _)) (le trivial)

theorem Good.echo (hv : V.Good) : ∃ d k, Nonempty (V.Echo d k) := by
  let W := span K (Set.range (V.diff 1))
  let d := finrank K W
  obtain ⟨P,e⟩ := Pivot.for_space W
  let f : S.I → Fin d → K := P.take ∘ V.diff 1
  have f1 : f 1 = 0 := by simp [f,diff]
  have hit i : P.put (f i) = V.diff 1 i :=
    P.hit (by rw [e]; exact subset_span ⟨i,rfl⟩)
  have aux (g) : ∃ Q : Pivot K (Fin d) V.v, ∀ i, Q.put (f i) = V.diff g i := by
    obtain ⟨T,hT,t⟩ := hv.transport g
    obtain ⟨H,rfl⟩ := Pivot.of_isometry T hT
    exact ⟨H.comp P,fun i ↦ (congrArg H.put (hit i)).trans (t i)⟩
  choose Q eq using aux
  have norm (i) : ‖withOne (f i)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    rintro (_|j)
    · exact norm_one.le
    · exact (norm_le_pi_norm (f i) j).trans ((P.norm_take _).trans (hv.norm_diff ..))
  obtain ⟨shift,k,hk⟩ := prescribe (with_span f (P.span_take e.symm) 1 f1) norm
  obtain ⟨anchor,l,hl⟩ := prescribe hv.span_diff (fun _ ↦ hv.norm_diff ..)
  obtain ⟨label,m,hm⟩ := prescribe hv.span_row (fun _ ↦ (hv.norm_row _).le)
  exact ⟨d,k+l+m,⟨⟨f,Q,eq,shift,hk.mono (by omega),anchor,hl.mono (by omega),
    label,hm.mono (by omega)⟩⟩⟩

namespace Echo

variable (A : V.Echo d k) (hv : V.Good)

include hv

private theorem norm_coords (i) : ‖A.coords i‖ ≤ 1 := by
  rw [← (A.P 1).norm_eq, A.eq]
  exact hv.norm_diff ..

private theorem factors (g i) {t} (w : V.v → Word K t) :
    redVec _ (V.diff g i) ⬝ᵥ w = redVec _ (A.coords i) ⬝ᵥ (A.P g).coords t w := by
  rw [← A.eq]
  exact (A.P g).eval (A.norm_coords hv i) _

variable {b : Board} {Q : Show G b} {n slots coarse fine t : ℕ} {cap : ℝ}
  (play : Q.Plays S n slots coarse fine cap)

include play

private theorem close {a : G} {o : b.O (Q.cue a)} {g} (hg : Q.atOrbit o g)
    (i j : S.I) {x : b.H (Q.cue (j.val*a))} (hx : Q.hi x (i.val*g)) :
    ‖A.coords i - A.coords j‖ ≤ grain K coarse := by
  obtain ⟨y,-,hy⟩ := hg
  rw [← (A.P g).norm_eq, map_sub, A.eq, A.eq, diff, diff, sub_sub_sub_cancel_right, ← map_sub]
  apply (norm_cut ..).trans
  have h := hv.row_close (play.cue_close hx)
  have k := hv.row_left (play.cue_close hy) j.val
  simpa only [sub_sub_sub_cancel_right] using ultr_sub h k

omit play hv in
private theorem fits_with {x y : Fin d → K} (hy : ‖y‖ ≤ 1)
    (h : ‖y - x‖ ≤ grain K (k+1)) :
    Fits k (withOne x) (withOne (redVec t y)) := by
  refine ⟨withOne y,?_,?_⟩
  · rintro (_|j)
    · exact .one
    · exact redVec_self hy j
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    rintro (_|j)
    · rw [Pi.sub_apply, withOne, withOne, sub_self, norm_zero]
      positivity
    · exact (norm_le_pi_norm (y-x) j).trans h

variable {R : Type} [CommRing R] {M : Mic G ι R} {rd : 𝓞 E →+* R} {pass}
  (hm : M.Good S fine rd pass)
  (seed : ι → G) {r r' : ℝ} (hr : 0 ≤ r) (cap_le : r * cap ≤ r') (cost : k+1 ≤ coarse)
  {tail : R →+* Word K t} (read : M.Reads V tail)

include A hm read hr cap_le cost

private theorem recovery (a : G) (p : S.I) :
    Nonempty (Calls.Recovery (M.calls Q seed r) tail k r' d V.v (V.diff a p)) := by
  choose f mat act using fun j ↦ play.cue_match a (A.shift j)
  let base := Q.cue a
  let g (o : b.O base) := Q.pick o
  have go (o) : Q.atOrbit o (g o) := Q.pick_spec _
  let z (u : G) := redVec t (cut V.v (V.row u))
  have hz (u) : RedVec (cut V.v (V.row u)) (z u) :=
    redVec_self ((norm_cut ..).trans (hv.norm_row _).le)
  refine ⟨{
    base := base
    critical_base := play.critical _
    side := fun j ↦ Q.cue ((A.shift j).val*a)
    critical := fun _ ↦ play.critical _
    sharp := fun _ ↦ (mul_le_mul_of_nonneg_left (play.cue_price _) hr).trans cap_le
    link := f
    matching := mat
    same := ?_
    offset := z ∘ g
    D := fun o ↦ (A.P (g o)).coords t
    surjective := fun _ ↦ (A.P _).onto t
    u := fun o ↦ redVec t (V.diff (g o) p)
    factors := fun _ ↦ ⟨_, A.factors hv _ p⟩
    fits := ?_
    approx := ?_
  }⟩
  · intro j o
    obtain ⟨x,rfl⟩ := Q.orb_surj _ o
    obtain ⟨i,hi,hx⟩ := act j x _ (go _)
    rw [hm.proj play seed r ⟨x,rfl,hx⟩, hm.invariant hi]
    rfl
  · intro o
    obtain ⟨x,-,hx⟩ := go o
    exact ⟨_, redVec_self (hv.norm_diff ..),
      (hv.diff_close (play.cue_close hx) p).trans (grain_le cost)⟩
  · intro o
    refine ⟨_, A.inner, ?_⟩
    intro j x eq
    obtain ⟨i,hi,hx⟩ := act j x (g o) (eq.symm ▸ go o)
    let i' : S.I := ⟨i,hi⟩
    refine ⟨_, fits_with (A.norm_coords hv i')
      ((A.close hv play (go o) i' _ hx).trans (grain_le cost)), ?_⟩
    intro w
    change cut _ (tail ∘ _) ⬝ᵥ w = z (g o) ⬝ᵥ w + _
    rw [hm.row play _ _ hx, read.row]
    change z (i*g o) ⬝ᵥ w = _
    rw [← A.factors hv, ← sub_eq_iff_eq_add', ← sub_dotProduct]
    exact congrArg (· ⬝ᵥ w) ((hz _).sub (hz _)).eq.symm

theorem recover : (M.calls Q seed r).Recover tail k r' d V.v :=
  ⟨_, A.outer, fun _ ↦ A.recovery hv play hm seed hr cap_le cost read _ _⟩

theorem highFrame : (M.calls Q seed r).HighFrame tail k r' := by
  refine ⟨fun i ↦ Q.slot (some (A.label i)) 0, _, A.high, ?_⟩
  intro i
  have z := play.slot_price (some (A.label i)) (Nat.zero_le _)
  rw [pow_zero, mul_one] at z
  refine ⟨play.late _ (Nat.zero_le _), (mul_le_mul_of_nonneg_left z hr).trans cap_le, ?_⟩
  intro x
  obtain ⟨g,hg⟩ := Q.hi_surj x
  rw [hm.row play _ _ hg, read.row]
  exact ⟨_, redVec_self (hv.norm_row _).le,
    (hv.row_close (play.slot_close hg)).trans (grain_le cost)⟩

end Echo

end Voice

/-- All frames in place (low and high voices possibly the same). -/
structure Cast (V : Voice S K ι) (U : Voice S L ι) (d k : ℕ) where
  echo : U.Echo d k
  seed : ι → G
  low : ApproxBasis (V.col ∘ seed) k

variable {V : Voice S K ι} {U : Voice S L ι}

theorem casting (hv : V.Good) (hu : U.Good) (k0 : ℕ) :
    ∃ d k, k0 ≤ k ∧ Nonempty (Cast V U d k) := by
  obtain ⟨d,k,⟨A⟩⟩ := hu.echo
  obtain ⟨seed,l,h⟩ := prescribe hv.span_col (fun _ ↦ (hv.norm_col _).le)
  exact ⟨d,k+l+k0, by omega, ⟨⟨A.mono (by omega),seed,h.mono (by omega)⟩⟩⟩

variable {d k s : ℕ} (A : Cast V U d k) (hv : V.Good) (hu : U.Good)
variable {b : Board} {Q : Show G b} {n slots coarse fine t : ℕ} {cap : ℝ}
  (play : Q.Plays S n slots coarse fine cap)

include A hv hu play

section

variable {R : Type} [CommRing R] {M : Mic G ι R} {rd : 𝓞 E →+* R} {pass}
  (hm : M.Good S fine rd pass)

include hm

theorem Cast.calls_good {pref : R →+* Word K t} {tail : R →+* Word L s}
    (low : M.Reads V pref) (high : M.Reads U tail)
    (lt : k ≤ t) (ls : k ≤ s) (cost : k+1 ≤ coarse)
    {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (le : r * cap ≤ r') :
    (M.calls Q A.seed r).Good rd pref tail pass r r' n k d U.v := by
  replace le : r * cap ≤ r' * Calls.slack n :=
    le.trans (le_mul_of_one_le_right hr' (Real.one_le_exp (Real.sqrt_nonneg _)))
  refine ⟨lt,ls,hm.basic play _ hr,⟨?_,_,A.low,?_⟩,
    A.echo.highFrame hu play hm _ hr le cost high, A.echo.recover hu play hm _ hr le cost high⟩
  · intro i x
    obtain ⟨g,hg⟩ := Q.lo_surj x
    rw [hm.col play _ _ hg, low.col]
    exact primitive_red (hv.norm_col _)
  · intro i x
    obtain ⟨g,hg⟩ := Q.lo_surj x
    rw [hm.col play _ _ hg, low.col]
    exact ⟨_, redVec_self (hv.norm_col _).le,
      (hv.col_close (play.low_close hg)).trans (grain_le cost)⟩

end

theorem Cast.mix (lt : k ≤ t) (ls : k ≤ s) (ft : t ≤ fine) (fs : s ≤ fine)
    (cost : k+1 ≤ coarse) (le : cap ≤ 1) :
    Mix.Good V.c U.c V.v U.v n k d
      ((mixed V U t s).calls Q A.seed (V.c.base ^ t)) :=
  have pos := pow_nonneg V.c.base_pos.le t
  A.calls_good hv hu play (mixed_good hv hu ft fs) mixed_fst mixed_snd lt ls cost pos pos
    (mul_le_of_le_one_right pos le)

omit A hu

variable (B : Cast V V d k) {l : ℕ}

private theorem Cast.stage (ht : t ≤ l) (hs : s ≤ l)
    (lt : k ≤ t) (ls : k ≤ l-s) (fl : l ≤ fine)
    (cost : k+1 ≤ coarse) (le : V.c.base ^ t * cap ≤ V.c.base ^ s) :
    Two.GoodStage V.c V.v ht hs n k d ((V.mic l).calls Q B.seed (V.c.base ^ t)) :=
  B.calls_good hv hv play (hv.mic fl) (Voice.reads _) (Voice.reads _) lt ls cost
    (pow_nonneg V.c.base_pos.le _) (pow_nonneg V.c.base_pos.le _) le

omit play

theorem Cast.two {a : Board} {P : Show G a} {slots' gap fine'} {link : Link a b}
    (small : P.Plays S n slots coarse fine (slim n))
    (large : Q.Plays S n slots' coarse fine' cap)
    (twin : Show.Twin S gap link P Q)
    (ht : t ≤ s) (hs : s ≤ l)
    (lt : k ≤ t) (ls : k ≤ s-t) (ll : k ≤ l-s)
    (fs : s ≤ fine) (fl : l ≤ fine')
    (cost : k+1 ≤ coarse) (le : V.c.base ^ t * cap ≤ V.c.base ^ s) :
    Two.Good V.c V.v ht hs n k d link
      ((V.mic s).calls P B.seed (V.c.base ^ t))
      ((V.mic l).calls Q B.seed (V.c.base ^ t)) where
  small := B.stage hv small _ _ lt ls fs cost
    (mul_le_of_le_one_right (pow_nonneg V.c.base_pos.le _) (slim_le n))
  large := B.stage hv large _ _ lt ll fl cost le
  compatible i := by
    obtain ⟨f,mat,h⟩ := twin.low (B.seed i)
    refine ⟨f,mat,?_⟩
    intro x
    obtain ⟨g,hg⟩ := Q.lo_surj x
    rw [(hv.mic fl).col large _ _ hg, (hv.mic fs).col small _ _ (h x g hg)]
    exact funext fun _ ↦ reduce_red hs _

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
