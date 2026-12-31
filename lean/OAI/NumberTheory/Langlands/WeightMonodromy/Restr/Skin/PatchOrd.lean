module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.Patch
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.PatchWedge
import OAI.NumberTheory.Langlands.PhaseFold

/-!
# Patch laws on ordinary Frobenius pairs

At an ordinary place a shifted-back band `K` and its partner `J` are
an exactly matched pair at equal total order. This gives forward inclusion of
`J` prefix in `K` rectangle up to a controlled depth. Conversely, up to
controlled depth a `K` prefix lies in the common bend, hence in the span of
suitable complementary `J` and `K` prefixes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open Real (exp)

namespace Skin

open Patch

variable {G V A : Type} {W : World V A G} {v : V}
  {R : Type*} [Lattice R] [Ranked R] {S : Skin G R}
  {P : PhaseData G} {B b w u T : ℝ} {J K : Band G}

structure Ordinary (P : PhaseData G) (W : World V A G) (v : V) : Prop where
  L : W.L v = P.L
  span : W.span ≤ P.L
  e : P.e = 1
  inj : Function.Injective P.row
  step (k) : P.row ((W.frob v)⁻¹ k) = P.step (P.row k)

private lemma veil (h : P.Valid) (o : Ordinary P W v) (hb : 0 ≤ b)
    {l r} (hr : r ≤ l + P.L) (s : (K.profile b).support ≤ Band.Ico l r) :
    P.Veil l b (K.profile b) := by
  refine ⟨hb, s.trans (fun _ ht => ⟨ht.1, ht.2.trans_le hr⟩), ?_⟩
  intro t d
  obtain ⟨k, rfl⟩ := h.row_surj d
  rw [PhaseData.raw, StepProfile.lump_of_injective _ _ o.inj, Band.profile_apply,
    max_eq_left hb]
  split <;> simp

private lemma pair (h : P.Valid) (o : Ordinary P W v)
    (hk : W.Short K) (hp : W.Pair v J K) (hb : 0 ≤ b) :
    ∃ j, P.Cluster K.left j b P.L (K.profile b) (J.profile b) ∧
      P.Exact j P.L (K.profile b) (J.profile b) ∧ Stock P j P.L ∧
      Strip P K.left j (K.profile b) (J.profile b) K.right := by
  obtain ⟨j, hj, eq⟩ := hp
  rw [o.L] at eq
  have strip : Strip P K.left j (K.profile b) (J.profile b) K.right := by
    have len : K.right - K.left ≤ P.L := le_trans hk o.span
    refine ⟨sub_nonneg.mp K.span_nonneg, by linarith,
      (K.support_profile_le _).trans K.le_hull, (J.support_profile_le _).trans ?_⟩
    rintro ⟨s, k⟩ hs
    have back : (s + -(j * P.L), (W.frob v ^ j) k) ∈ K := by
      rw [eq, Band.unshift]
      exact hs
    have : K.left ≤ s + -(j * P.L) ∧ s + -(j * P.L) < K.right :=
      K.le_hull back
    change K.left + j*P.L ≤ s ∧ s < K.right + j*P.L
    constructor <;> linarith
  have cross (k m) : P.cross j k m = P.L := by simp [PhaseData.cross, hj.ne', o.e]
  have exactPair : P.Exact j P.L (K.profile b) (J.profile b) :=
    fun _ _ _ _ _ _ => ⟨fun e => (hj.ne' e).elim, cross ..⟩
  have stock : Stock P j P.L := by
    intro r
    obtain ⟨k, hk'⟩ := h.row_surj r
    obtain ⟨m, hm⟩ := h.row_surj ((P.step ^ j) r)
    exact ⟨k, m, hk', hm, fun e => (hj.ne' e).elim, cross ..⟩
  have right : K.right + j*P.L ≤ K.left + j*P.L + P.L := by linarith [strip.upper]
  refine ⟨j, ⟨veil h o hb strip.upper strip.left, veil h o hb right strip.right,
    ?_, h.L_pos.le, fun _ _ _ _ _ _ => .inr (cross ..).ge⟩, exactPair, stock, strip⟩
  intro s r
  obtain ⟨k, rfl⟩ := h.row_surj r
  have step : P.row (((W.frob v)⁻¹ ^ j) k) = (P.step ^ j) (P.row k) := by
    simpa using P.row_step_zpow _ o.step k (j : ℤ)
  rw [← step, PhaseData.raw, PhaseData.raw,
    StepProfile.lump_of_injective _ _ o.inj,
    StepProfile.lump_of_injective _ _ o.inj,
    eq, Band.profile_shift, StepProfile.shift_apply, sub_neg_eq_add, inv_pow]
  rfl

namespace Good

variable (g : S.Good P B) (h : P.Valid) (o : Ordinary P W v)
include g h o

lemma forward (hw : 0 ≤ w) (hwu : w ≤ u) (fit : u ≤ B)
    (hk : W.Short K) (hp : W.Pair v J K)
    (hT : 0 ≤ T) (depth : T ≤ (u - w) * (exp K.left * W.L v)) :
    S.rect (J.profile w) T ≤ S.rect (K.profile u) T := by
  have hu := hw.trans hwu
  obtain ⟨j, cluster, _⟩ := pair h o hk hp hu
  obtain ⟨t, ht, e⟩ := portion hw hwu
  rw [← e, Band.profile_mul _ hu]
  refine (g.cross h.L_pos cluster fit ht hT (depth.trans (le_of_eq ?_))).2
  rw [o.L, ← e]
  ring

lemma reverse [Finite G] {u'} (hu' : 0 ≤ u') (hu : u' ≤ u) (hw : u - u' ≤ w)
    (fit : w + u' ≤ B) (hk : W.Short K) (hp : W.Pair v J K)
    {s} (hs : 0 ≤ s)
    (depth : s ≤ (w - (u - u')) * (exp K.left * W.L v))
    (room : (w + u') * (exp K.right * W.L v) ≤ T) :
    S.rect (K.profile u) s ≤ S.rect (J.profile w) T ⊔ S.rect (K.profile u') T := by
  have le : u ≤ w + u' := by linarith
  have hb := hu'.trans (hu.trans le)
  obtain ⟨j, cluster, he, stock, strip⟩ := pair h o hk hp hb
  apply le_trans (b := S.bend (K.profile (w + u')) ((w + u') * P.L))
  · obtain ⟨t, ht, e⟩ := portion (hu'.trans hu) le
    rw [← e, Band.profile_mul _ hb]
    apply g.low h.L_pos cluster.left fit ht (mul_nonneg hb h.L_pos.le) hs
    refine depth.trans (le_of_eq ?_)
    rw [o.L, ← e]
    ring
  obtain ⟨t, ht, e⟩ := portion hu' (hu.trans le)
  have e' : (1 - t) * (w + u') = w := by rw [sub_mul, one_mul, e]; ring
  rw [o.L, mul_comm (exp K.right), ← mul_assoc] at room
  have sew := (g.sew h.L_pos cluster fit he stock ht strip room).2
  rw [← Band.profile_mul K hb, ← Band.profile_mul J hb, e, e'] at sew
  rwa [sup_comm]

end Good
end Skin
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
