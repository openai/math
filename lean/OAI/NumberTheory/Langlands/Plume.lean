module

public import OAI.NumberTheory.Langlands.BF.RackBring
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.Rack.Kernel
import OAI.NumberTheory.Langlands.HasBound.Bounded
import OAI.NumberTheory.Langlands.Words

/-!
# Reading a floored image via a graph

In total units the gap to a graph reads the rank of the floored
image plus a fixed constant, with error bounded by interval tails
of the two testers. Proved first on bounded lattices.
-/

@[expose] public noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands

open BL BF Set
open scoped Ac

section

variable {C : Ac} [Abel C] [Tau C] {A B : FB C}
  (f : Mor (bd C A) (bd C B)) (x : BL A) (y : BL B)

lemma BF.push_neg_eq : push (-f) x y = push f x y :=
  le_antisymm ((push_le ..).mpr ⟨(sends_push _ _ _).neg, le_push ..⟩)
    ((push_le ..).mpr ⟨by simpa using (sends_push (-f) x y).neg, le_push ..⟩)

lemma BF.push_le_snd {N : BL B} (h : Sends bsnd (act (bshear f) (x.sum y)) N) :
    push f x y ≤ N := by
  have t := (sends_act _ _).seq h
  have l : binl ≫ₐ (bshear f).hom = binl + f ≫ₐ binr := bip.inl_shear_hom f
  have r : binr ≫ₐ (bshear f).hom = binr := bip.inr_shear_hom f
  rw [sends_from_sum, ← Mor.seq_assoc, ← Mor.seq_assoc binr, l, r, Mor.add_seq] at t
  simpa [binr, binl, bsnd, push_le] using t

lemma Length.bGap_to_graph (ℓ : Length C ℝ) (u : BL A) (v : BL B) :
    ℓ.bGap (x.sum y) (act (bshear f) (u.sum v)) ∈
      Icc (ℓ.bGap (push f x y) v) (ℓ.bGap (push f x y) v + ℓ.bGap x u) := by
  rw [← bGap_act (bshear f).symm, act_symm_act,
    show (bshear f).symm = bshear (-f) from (bip.shear_neg _).symm,
    ← push_neg_eq f x y]
  constructor
  · let z := act (bshear (-f)) (x.sum y)
    refine (ℓ.bGap_mono (push_le_snd _ _ _ (sends_push bsnd z v)) le_rfl).trans ?_
    exact (ℓ.bGap_push_le _ _ _ (sends_snd u v)).trans_eq (by rw [ℓ.bGap_of_le le_rfl, add_zero])
  · exact (ℓ.bGap_mono (le_sup_left (b := x.sum y)) le_rfl).trans_eq (by
      rw [sup_shear, ℓ.bGap_sum, add_comm])

end

namespace BF

universe u

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}]
  {A B : Row (FB C)} (f : Wire A B) (n : ℝ)

lemma weigh_gap (x y : BL A.obj) :
    A.dim * gap (A.point x) (A.point y) = (len C).bGap x y := by
  rw [Row.gap_point, ← mul_assoc, mul_inv_cancel₀ A.dim_ne_zero, one_mul, gap_eq_bGap]

variable (x : FB.system C A) (y : FB.system C B)

lemma gap_to_plume :
    (fbSame A B).sum.dim * gap ((FB.system C).sum (fbSame ..) x y) (plume f n) ∈
      Icc (B.dim * gap (bring f x y) (shift 0 (-n)))
        (B.dim * gap (bring f x y) (shift 0 (-n)) + A.dim * gap x (shift 0 n)) := by
  induction x, y using point_pair
  · have p := BTMetric.continuous_gap.comp
      (((FB.system C).continuous_sum (fbSame A B)).prodMk
        (continuous_const (y := plume f n)))
    have q := BTMetric.continuous_gap.comp
      ((continuous_bring f continuous_fst continuous_snd).prodMk
        (continuous_const (y := shift 0 (-n))))
    exact (isClosed_le (continuous_const.mul q) (continuous_const.mul p)).inter
      (isClosed_le (continuous_const.mul p) ((continuous_const.mul q).add
        (continuous_const.mul (BTMetric.continuous_gap.comp
          (continuous_fst.prodMk continuous_const)))))
  · rw [bring_point, ← Row.point_sum, plume, ← A.point_base, ← B.point_base,
      ← Row.point_shift, ← Row.point_shift, weigh_gap, weigh_gap, weigh_gap]
    exact (len C).bGap_to_graph ..

/-- Rank reading, in probability units of the target row. -/
def viaPlume : ℝ :=
  (fbSame A B).sum.dim / B.dim * gap ((FB.system C).sum (fbSame ..) x y) (plume f n) - n

def plumeError (n : ℝ) (x : FB.system C A) (y : FB.system C B) : ℝ :=
  A.dim / B.dim * gap x (shift 0 n) + gap (shift 0 (-n)) y

lemma read_plume :
    viaPlume f n x y ∈ Icc (rk (bring f x y)) (rk (bring f x y) + plumeError n x y) := by
  let v : FB.system C B := shift 0 (-n)
  let z := bring f x y
  have e : gap z v = rk z + n + gap v z := by
    have r : rk v = -n := by unfold v; simp [BT.rk_shift]
    unfold gap
    rw [r, inf_comm]
    ring
  obtain ⟨l, u⟩ := gap_to_plume f n x y
  change B.dim * gap z v ≤ _ at l
  change _ ≤ B.dim * gap z v + _ at u
  rw [e] at l u
  unfold viaPlume
  rw [div_mul_eq_mul_div]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ B.dim_pos, mul_comm _ B.dim]
    exact le_trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (gap_nonneg v z)) B.dim_pos.le) l
  · refine (sub_le_sub_right (div_le_div_of_nonneg_right u B.dim_pos.le) _).trans ?_
    rw [add_div, mul_div_cancel_left₀ _ B.dim_ne_zero, plumeError, div_mul_eq_mul_div]
    have t : gap v z ≤ gap v y := gap_anti_right (le_bring ..) _
    change rk z + n + gap v z + _ - _ ≤ rk z + (_ + gap v y)
    linarith

end BF
end OAI.NumberTheory.Langlands

/-! ## Laxity of natural transfers

The rank reading at the center costs at most the terminal
rank, by transfer gap control and fixed plumes. Using already
floored inputs this gives the actual inequality on images.
Laxity is stable under composition by using a low intermediate
floor and taking its tail away.
-/

namespace OAI.NumberTheory.Langlands.BF

open _root_.Filter Rack
open scoped Ac Topology

universe u

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}]
  {A B D : Row (FB C)}

lemma bring_floor_bound (g : Wire A B) {c} (hg : Bound g c)
    (y : FB.system C B) (t : ℝ) :
    bring g (shift 0 t) y ≤ y ⊔ shift 0 (c + t) := by
  have h := shift_mono ((bound_iff_bring ..).mp hg) (le_refl t)
  rw [← bring_shift, shift_shift] at h
  refine (bring_mono g le_rfl (le_sup_right (a := shift 0 (c + t)))).trans ?_
  rw [bring_sup_right, sup_comm y]
  exact sup_le_sup h le_rfl

lemma seq_floor_bound (f : Wire A B) (g : Wire B D) {c} (hg : Bound g c)
    (x : FB.system C A) (z : FB.system C D) (n : ℝ) :
    gap (bring g (bring f x (shift 0 (-n - c))) z) (bring (f ≫ₐ g) x z) ≤
      gap (shift 0 (-n)) z := by
  rw [bring_seq]
  refine (gap_mono_left (bring_mono _ le_rfl (bring_floor_bound g hg z _)) _).trans ?_
  rw [bring_sup_right, add_sub_cancel, sup_comm, BT.gap_sup_of_le _ le_rfl]
  exact gap_anti_right (le_bring ..) _

variable {Ω : Type*} {J : JensenTest Ω} {T : NatTransfer J (FB.system C)}
  {f : Ω → Wire A B} {x : Ω → FB.system C A} {y : Ω → FB.system C B}

def Lax (T : NatTransfer J (FB.system C)) (f : Ω → Wire A B) : Prop :=
  ∀ {x y}, HasBound x → HasBound y →
    bring (f J.center) (T.map A x) (T.map B y) ≤
      T.map B (fun s => bring (f s) (x s) (y s))

private lemma low_tail (J : JensenTest Ω) (k : HasBound y) :
    Tendsto (fun n => J.source (fun s => gap (shift 0 (-n)) (y s))) atTop (𝓝 0) := by
  simpa only [gap_shift_right] using tendsto_mean_gap_shift J.source (HasBound.const 0) k

private lemma avg_read
    (p : ∀ n, (fun s => plume (f s) n) ∈ carried T _)
    (hx : HasBound x) (hy : HasBound y) (e : ∀ s, bring (f s) (x s) (y s) = y s)
    (n : ℝ) :
    rk (bring (f J.center) (T.map A x) (T.map B y)) ≤ rk (T.map B y) +
      (A.dim / B.dim * J.source (fun s => gap (x s) (shift 0 n)) +
        J.source (fun s => gap (shift 0 (-n)) (y s))) := by
  let i := fbSame A B
  obtain ⟨bp, cp⟩ := p n
  have bs := hx.lmsSum i hy
  have u := (T.map i.sum).gap_le bs bp
  rw [cp, T.sum i hx hy] at u
  refine (read_plume _ n _ _).1.trans ?_
  refine (sub_le_sub_right (mul_le_mul_of_nonneg_left u
    (div_nonneg i.sum.dim_pos.le B.dim_pos.le)) _).trans ?_
  have b := (bs.btGap bp).const_mul (i.sum.dim / B.dim) |>.sub (HasBound.const n)
  have k := hy.btRank.add (((hx.btGap (HasBound.const (shift 0 n))).const_mul (A.dim / B.dim)).add
    ((HasBound.const (shift 0 (-n))).btGap hy))
  have t := J.source.mono b k (fun s => (read_plume (f s) n (x s) (y s)).2.trans_eq
    (congrArg (fun z => rk z + _) (e s)))
  rw [(T.map B).rank hy]
  simpa only [Mean.sub, Mean.add, Mean.const_mul, Mean.const] using t

lemma lax_of_plume (p : ∀ n, (fun s => plume (f s) n) ∈ carried T _)
    {c} (hc : ∀ s, Bound (f s) c) :
    Lax T f := by
  intro x y hx hy
  let z s := bring (f s) (x s) (y s)
  have hz : HasBound z := hasBound_bring _ hc hx hy
  have hyz : T.map B y ≤ T.map B z := by
    rw [← gap_nonpos]
    refine ((T.map B).gap_le hy hz).trans ?_
    simp [z, gap_eq_zero.mpr (le_bring ..)]
  refine (bring_mono _ le_rfl hyz).trans ?_
  rw [← gap_nonpos, gap, inf_eq_right.mpr (le_bring ..), sub_nonpos]
  refine ge_of_tendsto' (x := atTop) ?_ (avg_read p hx hz (fun _ => bring_self ..))
  simpa using (tendsto_const_nhds (x := rk (T.map B z))).add
    (((tendsto_mean_gap_shift J.source hx (HasBound.const 0)).const_mul (A.dim / B.dim)).add
      (low_tail J hz))

lemma Lax.seq {g : Ω → Wire B D} {a b} (lf : Lax T f) (lg : Lax T g)
    (hf : ∀ s, Bound (f s) a) (hg : ∀ s, Bound (g s) b) :
    Lax T (fun s => f s ≫ₐ g s) := by
  intro x z hx hz
  have h := hasBound_bring _ (fun s => (hf s).seq (hg s)) hx hz
  rw [← gap_nonpos]
  refine ge_of_tendsto' (low_tail J hz) (fun n => ?_)
  let y : Ω → FB.system C B := fun _ => shift 0 (-n - b)
  have hy : HasBound y := .const _
  have hu := hasBound_bring _ hf hx hy
  have v := (bring_mono (g J.center) (lf hx hy) le_rfl).trans (lg hu hz)
  rw [bring_seq] at v
  have hw := hasBound_bring _ hg hu hz
  exact (gap_mono_left ((bring_mono _ le_rfl (le_bring ..)).trans v) _).trans
    (((T.map D).gap_le hw h).trans (J.source.mono (hw.btGap h) ((HasBound.const _).btGap hz)
      (fun s => seq_floor_bound _ _ (hg s) _ _ _)))

theorem Player.lax (p : Player Set.univ (carried T) f) : Lax T f := by
  induction p with
  | fixed f =>
    obtain ⟨_, h⟩ := exists_bound f
    exact lax_of_plume (fun n => ⟨.const _, Transfer.map_const ..⟩) (fun _ => h)
  | plume b p =>
    obtain ⟨_, b⟩ := b
    exact lax_of_plume p (fun s => b s trivial)
  | seq f g i j =>
    obtain ⟨_, hf⟩ := f.bounded
    obtain ⟨_, hg⟩ := g.bounded
    exact i.seq j (fun s => hf s trivial) (fun s => hg s trivial)

end OAI.NumberTheory.Langlands.BF
