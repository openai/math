module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Stamp
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Projection
import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Project
import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.SubfieldCast

/-!
# Painting on a tile

Project single layers, at the fixed place, to the emitter. A layer
contains an optional vertical component, but here not at other
primes. Prove the fit theorem via small-slab loss and superadditivity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Batch

open ArithmeticGeometry.Langlands

open _root_.NumberField EN Thick Filter Topology

set_option linter.unusedSectionVars false

attribute [local instance] EngineRoom.finite

variable [EngineRoom]
    {G : Geo kit} [Control G] [Split G] [Gauge G]
    {gs : ℕ → Geo finiteKit} [∀ j, Control (gs j)] [∀ j, Split (gs j)]
    {K : GField} {q : Nat.Primes} [Fact q.val.Prime]
    (B : Batch gs q) (L : GeoLimit gs G)
    (w : Site K q) (p : Nat.Primes) (D : ℝ)
    {x y : StepProfile K.G} {d e t u : ℝ}

abbrev shade (x : StepProfile K.G) (d t : ℝ) : Bolt gs K :=
  B.run w x d t

/-- Projection of a layer to a tile. -/
def paint (x : StepProfile K.G) (d t : ℝ) : Em G (tile K p D).label :=
  (B.shade w x d t).out L p D

lemma bound (x) (d t) : (B.shade w x d t).Bound (max t 0) :=
  B.valid.mono fun _ v => (v w).bound ..

lemma shade_mono (le : x ≤ y) (de : d ≤ e) (tu : t ≤ max u 0) :
    ∀ᶠ j in U.f, B.shade w x d t j ≤ B.shade w y e u j :=
  B.valid.mono fun _ v => (v w).mono le de tu

lemma carried (x) (hd : 0 ≤ d) (ht : 0 < t) :
    ∃ b : Port K, b.width = w.P.cost x + d + w.toll x * t ∧ (B.shade w x d t).On b :=
  let ⟨b,e,h⟩ := B.holds w x hd ht
  ⟨b,e,h,_,B.bound ..⟩

lemma safe (x) (d t) : (B.shade w x d t).Safe :=
  let ⟨_,_,h⟩ := B.carried w x (le_max_right d 0)
    (zero_lt_one.trans_le (le_max_right t 1))
  h.isSafe.down (B.shade_mono w le_rfl (le_max_left ..)
    (le_max_of_le_left (le_max_left ..)))

lemma mass (x) (hd : 0 ≤ d) (t) : (B.shade w x d t).mass =
    (x.mass + K.d * d) * max t 0 :=
  (B.len w x hd t).limUnder_eq

lemma low (x) (d t) : 0 ≤ B.paint L w p D x d t :=
  (B.safe ..).nonneg ..

lemma cap (x) (d t) : B.paint L w p D x d t ≤ Em.c G _ (max t 0) :=
  (B.safe ..).bound L p D (B.bound ..)

lemma high (x) (d) (ht : 0 ≤ t) : B.paint L w p D x d t ≤ Em.c G _ t :=
  (B.cap ..).trans_eq (by rw [max_eq_left ht])

lemma cold (x) (d) (ht : t ≤ 0) : B.paint L w p D x d t = 0 :=
  le_antisymm (by simpa [ht] using B.cap L w p D x d t) (B.low ..)

lemma mono (le : x ≤ y) (de : d ≤ e) (tu : t ≤ u) :
    B.paint L w p D x d t ≤ B.paint L w p D y e u :=
  (B.safe ..).mono L p D (B.shade_mono w le de (le_max_of_le_left tu))

lemma drop (x) (d t) (hu : 0 ≤ u) :
    0 ⊔ shift (B.paint L w p D x d t) (-u) = B.paint L w p D x d (t-u) := by
  rw [paint, ← (B.safe ..).out_drop L p D hu]
  exact ((B.safe ..).congr L p D (B.valid.mono fun _ v => ((v w).drop _ _ _ hu).symm)).symm

lemma gap_cap (x) (d t) (hu : 0 ≤ u) :
    gap (B.paint L w p D x d t) (Em.c G _ u) = rk (B.paint L w p D x d (t-u)) := by
  rw [Bolt.valley,B.drop L w p D x d t hu]

lemma superadd (x) (d) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    rk (B.paint L w p D x d t) + rk (B.paint L w p D x d u) ≤
      rk (B.paint L w p D x d (t+u)) := by
  have h := B.gap_cap L w p D x d (t+u) hu
  rw [add_sub_cancel_right,gap] at h
  rw [← h]
  rw [add_comm, ← add_sub_assoc, sub_le_iff_le_add, add_comm]
  exact add_le_add le_rfl (rk_mono (le_inf
    (B.mono L w p D le_rfl le_rfl (le_add_of_nonneg_left ht)) (B.high _ _ _ _ _ _ hu)))

private lemma no_loss (f : ℝ → ℝ) (c : ℝ)
    (h : ∀ t u, 0 < t → 0 < u → f (t+u) ≤ f t + f u)
    (bd : ∀ t, 0 < t → f t ≤ c*t^2) (t) (ht : 0 < t) : f t ≤ 0 := by
  have k (u) (hu : 0 < u) (n : ℕ) (hn : 0 < n) : f (n*u) ≤ n*f u := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      push_cast; rw [add_mul,add_mul,one_mul,one_mul]
      exact (h _ _ (by positivity) hu).trans (add_le_add ih le_rfl)
  refine ge_of_tendsto (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    (a := c*t^2) (α := ℕ)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < (n:ℝ) := by positivity
  have e := k (t/n) (by positivity) n hn
  rw [mul_div_cancel₀ t p.ne'] at e
  refine e.trans ((mul_le_mul_of_nonneg_left (bd _ (by positivity)) p.le).trans_eq ?_)
  field_simp

/-- Fit theorem. Even an exact fit, with no slack for the carrying ports,
is enough. -/
lemma full (hd : 0 ≤ d) (fit : w.P.cost x + d ≤ D) (t) :
    (B.shade w x d t).Full L p D := by
  refine ⟨B.safe .., le_antisymm ?_ ((B.safe ..).loss_nonneg ..)⟩
  have eq (u) : (B.shade w x d u).loss L p D =
      (x.mass + K.d * d) * max u 0 - rk (B.paint L w p D x d u) := by
    rw [Bolt.loss, B.mass w x hd]
    rfl
  rcases le_or_gt t 0 with ht|ht
  · rw [eq,B.cold _ _ _ _ _ _ ht,Em.rk_zero,max_eq_right ht]; simp
  refine no_loss (fun u => (B.shade w x d u).loss L p D) (K.d * w.toll x) ?_ ?_ t ht
  · intro u v hu hv
    rw [eq,eq,eq,max_eq_left (add_nonneg hu.le hv.le),max_eq_left hu.le,max_eq_left hv.le,mul_add]
    linarith only [B.superadd L w p D x d hu.le hv.le]
  · intro u hu
    obtain ⟨b,e,k⟩ := B.carried w x hd hu
    refine (k.loss_bound L p D (B.bound ..)
      (mul_nonneg (w.toll_pos x).le hu.le) (e.le.trans (add_le_add fit le_rfl))).trans_eq ?_
    rw [max_eq_left hu.le]; ring

lemma rank (hd : 0 ≤ d) (fit : w.P.cost x + d ≤ D) (t) :
    rk (B.paint L w p D x d t) = (x.mass + K.d * d) * max t 0 :=
  (B.full L w p D hd fit t).rank.trans (B.mass w x hd t)

lemma trim (hd : 0 ≤ d) (fit : w.P.cost x + d ≤ D)
    (hu : 0 ≤ u) (le : u ≤ t) :
    B.paint L w p D x d t ⊓ Em.c G _ u = B.paint L w p D x d u := by
  refine (eq_of_le_of_rk_ge (le_inf (B.mono L w p D le_rfl le_rfl le)
    (B.high L w p D _ _ hu)) ?_).symm
  have h := B.gap_cap L w p D x d t hu
  rw [gap,B.rank L w p D hd fit, B.rank L w p D hd fit (t-u),
    max_eq_left (hu.trans le),max_eq_left (sub_nonneg.mpr le),mul_sub] at h
  rw [B.rank L w p D hd fit u,max_eq_left hu]
  linarith only [h]

lemma lip (hd : 0 ≤ d) (hu : 0 ≤ u) (le : u ≤ t) (x) :
    gap (B.paint L w p D x d t) (B.paint L w p D x d u) ≤
      (x.mass + K.d*d)*(t-u) := by
  have h := (B.safe w x d t).loss_mono L p D
    (B.shade_mono w le_rfl le_rfl (le_max_of_le_left le))
  rw [Bolt.loss,Bolt.loss,B.mass w x hd, B.mass w x hd,
    max_eq_left hu,max_eq_left (hu.trans le)] at h
  rw [gap,inf_eq_right.mpr (B.mono L w p D le_rfl le_rfl le),paint,paint,mul_sub]
  linarith only [h]

lemma runs [BoxBranchAPI] {δ c} (hd : 0 ≤ d)
    (h : w.Outrun x d y e δ c) (le : t ≤ δ*c) :
    B.paint L w p D x d t ≤ B.paint L w p D y e t := by
  rcases le_or_gt t 0 with ht|ht
  · rw [B.cold L w p D x d ht]
    exact B.low ..
  refine gap_eq_zero.mp (le_antisymm ?_ (gap_nonneg ..))
  have k : Tendsto (fun u => (x.mass + K.d*d)*(t-u)) (𝓝[<] t) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := t) |>.sub
      (show Tendsto id (𝓝[<] t) (𝓝 t) from nhdsWithin_le_nhds)
      |>.const_mul (x.mass + K.d*d))
  apply ge_of_tendsto k
  filter_upwards [Ioo_mem_nhdsLT ht] with u hu
  have e' : B.paint L w p D x d u ≤ B.paint L w p D y e u :=
    (B.safe ..).mono L p D (B.outrun w hd h hu.1.le (hu.2.trans_le le))
  exact (gap_anti_right (e'.trans (B.mono L w p D le_rfl le_rfl hu.2.le)) _).trans
    (B.lip L w p D hd hu.1.le hu.2.le x)

lemma clash {b c} (h : w.SplitCost x y d c b)
    (hd : 0 ≤ d) (fit : w.P.cost (x ⊔ y) + d ≤ D) (t) :
    rk (B.paint L w p D x 0 t ⊓ B.paint L w p D y d t) ≤ c*b*x.cost := by
  let X := B.shade w x 0 t
  let Y := B.shade w y d t
  have f := B.full L w p D hd fit t
  have fx : ∀ᶠ j in U.f, X j ≤ B.shade w (x ⊔ y) d t j :=
    B.shade_mono w le_sup_left hd (le_max_left ..)
  have fy : ∀ᶠ j in U.f, Y j ≤ B.shade w (x ⊔ y) d t j :=
    B.shade_mono w le_sup_right le_rfl (le_max_left ..)
  have both : (X ⊔ Y).Full L p D :=
    f.down ((fx.and fy).mono fun _ i => sup_le i.1 i.2)
  change rk (X.out L p D ⊓ Y.out L p D) ≤ _
  rw [← add_le_add_iff_left (rk (X.out L p D ⊔ Y.out L p D)),
    rk_sup_add_rk_inf, ← (f.down fx).safe.out_sup L p D (f.down fy).safe,
    both.rank,(f.down fx).rank,(f.down fy).rank]
  refine le_of_tendsto_of_tendsto
    (((f.down fx).safe.tendsto L).add ((f.down fy).safe.tendsto L))
    ((both.safe.tendsto L).add_const _) ?_
  filter_upwards [B.valid] with j v
  rw [← add_div, div_add' _ _ _ (pow_ne_zero 2 (N_pos j).ne')]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (v w).clash h hd t

/-- Vertical layer: residue digit. -/
lemma digit (d t) : B.paint L w p D 0 d t =
    send (residue K p D (tile K q d)) (Em.c G _ (max t 0)) := by
  let P := B.shade w 0 d t
  let a := tile K q d
  have r : ∀ᶠ j in U.f, (P j).Rep (a.red j).toAddMonoidHom
      (Em.c _ _ (max t 0 * N j)) := by
    refine B.valid.mono fun j v => ?_
    change ((B.stamp j).print ..).Rep ..
    rw [(v w).vertical]
    exact Echo.rep_tap (a.surjective_red j) (mul_nonneg (le_max_right ..) (N_pos j).le)
  have h : P.On a := ⟨r.mono fun _ x => x.fits, _, B.bound ..⟩
  have e : P.edge L a = Em.c G _ (max t 0) :=
    (h.rep L).unique ((L.em_c _ (temp.tendsto_T _)).congr
      (r.mono fun _ x => (x.fits.rep.uniq x).symm))
  rw [paint,h.out,e]
  rfl

/-- The tested ramp. -/
def ramp (J : Band K.G) (u t : ℝ) :=
  (ribbon (series B.jets K w.emb) J u t).out L p D

lemma geometry : ∀ᶠ j in U.f, (series B.jets K w.emb j).Geometry w.emb :=
  B.built.mono fun _ k => k.geometry _

lemma ribbon_le (J u t) :
    ∀ᶠ j in U.f, ribbon (series B.jets K w.emb) J u t j ≤
      B.shade w (J.profile u) 0 t j :=
  (B.valid.and (ribbon_box (J := J) (w := u) (t := t) (B.geometry w))).mono fun _ k =>
    k.2.trans_eq ((k.1 w).box ..).symm

lemma candidate (J) (hu : 0 < u) (ht : 0 < t) (fit : w.P.cost (J.profile u) ≤ D) :
    Candidate L (series B.jets K w.emb) p D J u t (B.ramp L w p D J u t) :=
  ribbon_candidate (B.geometry w) hu ht
    ((B.full L w p D le_rfl (by simpa using fit) t).down (B.ribbon_le w J u t))

lemma ramp_le (J u t) : B.ramp L w p D J u t ≤ B.paint L w p D (J.profile u) 0 t :=
  (B.safe ..).mono L p D (B.ribbon_le w J u t)

lemma le_ramp (J r t) (hu : 0 ≤ u) (le : u ≤ 1) :
    B.paint L w p D (J.profile (u*r)) 0 ((1-u)*t) ≤ B.ramp L w p D J r t := by
  refine ((B.safe ..).down (B.ribbon_le w J r t)).mono L p D ?_
  filter_upwards [B.valid,
    box_ribbon (J := J) (w := r) (t := t) (B.geometry w) hu le] with j v k
  exact ((v w).box ..).trans_le k


set_option backward.isDefEq.respectTransparency.types false in
/-- Project after a digit cut. -/
lemma project_paint (x) (hd : 0 ≤ d) (t) {D'} {δ : Digits} (h : Fold.Desk.Cut D D' δ) :
    send (project K p D D' δ) (B.paint L w p D x (d + δ q) t) =
      B.paint L w p D' x d t := by
  let P := B.shade w x (d + δ q) t
  let Q := B.shade w x d t
  let z (j) : 𝓞 K := δ.factor j
  let F j := AddMonoidHom.mulLeft (z j)
  obtain ⟨a,r⟩ : P.Safe := B.safe ..
  let g j := AddMonoidHom.mulLeft (a.red j (z j))
  have hg : ∀ j y, g j (a.red j y) = a.red j (F j y) :=
    fun j y => (map_mul (a.red j) (z j) y).symm
  have s := r.pull (c := a) F g hg
  change send (project K p D D' δ) (P.out L p D) = Q.out L p D'
  refine Eq.trans (b := (P.pull F).out L p D') ?_ ?_
  · rw [s.out, r.out, r.move (c := a) L F g hg, ← send_comp, ← send_comp, residue_project _ _ h,
      move_residue K p D' a a g z hg]
  have fin : ∀ᶠ j in U.f, Q j ≤ P.pull F j ∧
      (P.pull F j).len ≤ (Q j).len + K.d * Real.log q.val * (max t 0 * N j) :=
    B.valid.mono fun _ v => (v w).shift x hd t h.widths
  refine (s.isSafe.saved L p D' (fin.mono fun _ k => k.1) ?_).symm
  rw [← add_zero Q.mass]
  have b : Q.Safe := B.safe ..
  refine le_of_tendsto_of_tendsto (s.isSafe.tendsto L)
    ((b.tendsto L).add (tendsto_const_nhds.div_atTop tendsto_N
      (a := K.d * Real.log q.val * max t 0))) ?_
  refine fin.mono fun j k => (div_le_div_of_nonneg_right k.2 (sq_nonneg _)).trans_eq ?_
  rw [add_div, ← mul_assoc]
  congr 1
  have := N_pos j
  field_simp

set_option backward.isDefEq.respectTransparency.types false in
lemma through {K' : GField} (w' : Site K' q)
    (h : K ≤ K') (he : w'.emb.comp (GField.incl h) = w.emb)
    (ξ : 𝓞 K') (x : StepProfile K.G) (d t) :
    send (onTile p D (inclMul h ξ))
      (B.paint L w' p D (x.comap (GField.res h)) d t) ≤ B.paint L w p D x d t := by
  let P := B.shade w' (x.comap (GField.res h)) d t
  let F (_ : ℕ) := inclMul h ξ
  have le : (P.pull F).out L p D ≤ B.paint L w p D x d t :=
    (B.safe w x d t).mono L p D
      (B.valid.mono fun _ v => (v w).through w' h he x d t ξ)
  refine le_of_eq_of_le ?_ le
  obtain ⟨b,r⟩ : P.Safe := B.safe ..
  let f j := (b.red j).comp (RingOfIntegers.mapRingHom (GField.incl h))
  let a : Port K :=
    { ideal := fun j => RingHom.ker (f j)
      properSize := fun _ k =>
        @not_finite (𝓞 K) _ (Finite.of_injective _ ((RingHom.injective_iff_ker_eq_bot _).mpr k))
      regular := b.regular.mono (Eventually.of_forall fun j =>
        logCard_le_of_injective
          (Subtype.val_injective.comp (RingHom.quotientKerEquivRange (f j)).injective)) }
  let g (j) : a.cell j →+ b.cell j :=
    (.comp (.mulLeft (b.red j ξ))
      (Ideal.Quotient.lift _ (f j) (fun _ => id)).toAddMonoidHom)
  have hg : ∀ j y, g j (a.red j y) = b.red j (inclMul h ξ y) := by
    intro j y
    rw [inclMul_apply,map_mul]
    rfl
  change send (onTile p D (inclMul h ξ)) (P.out L p D) = (P.pull F).out L p D
  rw [(r.pull F g hg).out, r.out, r.move L F g hg, ← send_comp, ← send_comp,
    onTile_residue p D _ a b g hg]

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Batch
