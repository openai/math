module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Coupons
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.DuoShift
public import OAI.NumberTheory.Langlands.LatticeModifications.Melody.EnamelTune
public import OAI.NumberTheory.Langlands.LatticeModifications.Melody.Anthem
import OAI.NumberTheory.Langlands.LatticeModifications.FacetTail

/-!
# One array plays high enough (with slack)

Fix ceiling and lag. Obtain array funding any finite set of coupon
promises by taking unions. Secants control the profile at their right
ends, so with a positive lag we can dominate a model pitch through
the ceiling.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open CategoryTheory.Langlands

open Filter FieldSetup Langlands.Depths
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y}
    {A : Badges} {b : Bouquet r}
    [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p} {i : I}

section
variable (e : f.Single) (s : Finset (r.poses A i)) {u w h a : ℝ}

def cant (hu : 0 < u) (w h : ℝ) : Melody :=
  Melody.reverse h hu (scale_pos f r A i) (pack e s w (u*h)).obj

lemma pack_killed (hh : 0 ≤ h) (hw : h ≤ w) : Killed h (pack e s w h).obj :=
  killed_cut_finSup (fun _ _ => killed_genTail hh hw le_rfl _)

lemma pack_lower (hh : h ≤ w) (ha : 0 ≤ a) :
    (tau a _).push (pack e s w h) = pack e s w (h-a) := by
  apply eq_of_forall_ge_iff
  intro t
  rw [Mor.push_le_iff, pack, pack, Finset.sup_le_iff, Finset.sup_le_iff]
  simp_rw [← Mor.push_le_iff, lower_genTail hh ha]

lemma pack_gap (hh : h ≤ w) (ha : a ≤ h) :
    gap (pack e s w h) (pack e s w a) =
      rk (pack e s w h) - rk (pack e s w a) := by
  have le : pack e s w a ≤ pack e s w h := by
    rw [← sub_sub_cancel h a, ← pack_lower e s hh (sub_nonneg.mpr ha)]
    generalize pack e s w h = x
    calc
      _ = ((x.incl).seq (tau (h-a) _)).range := by rw [Mor.range_seq,Sb.range_incl]
      _ ≤ x := by
        rw [← tau_nat,Mor.range_seq]
        exact (x.incl.push_le_range _).trans_eq (Sb.range_incl _)
  rw [gap,inf_eq_right.mpr le]

lemma cant_tune (hu : 0 < u) (hw : u*h ≤ w) (ha : 0 ≤ a) (hah : a ≤ h) :
    (cant e s hu w h).tune a =
      rk (pack e s w (u*a)) / (u*scale f r A i) := by
  have hh := ha.trans hah
  rw [cant, Melody.reverse_tune _ _ hh (pack_killed e s (mul_nonneg hu.le hh) hw) ha hah,
    pack_lower e s hw (mul_nonneg hu.le (sub_nonneg.mpr hah)), mul_sub, sub_sub_cancel]


private lemma cant_pitch {b c : ℝ} (hu : 0 < u) (hw : u*h ≤ w)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ h)
    (bound : u * (b-a) * c * scale f r A i ≤
      gap (pack e s w (u*b)) (pack e s w (u*a))) :
    c ≤ (cant e s hu w h).pitch b := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  refine le_trans ?_ (tune_cost _ hab.le)
  have sp := mul_pos hu (scale_pos f r A i)
  rw [cant_tune e s hu hw (ha.trans hab.le) hb, cant_tune e s hu hw ha (hab.le.trans hb),
    ← sub_div, le_div_iff₀ sp,
    ← pack_gap e s ((mul_le_mul_of_nonneg_left hb hu.le).trans hw)
      (mul_le_mul_of_nonneg_left hab.le hu.le)]
  exact le_trans (by apply le_of_eq; ring) bound

private lemma cant_mono {s t : Finset (r.poses A i)} (hst : s ⊆ t)
    (hu : 0 < u) (w h x : ℝ) :
    (cant e s hu w h).pitch x ≤ (cant e t hu w h).pitch x := by
  have p : pack e s w (u*h) ≤ pack e t w (u*h) := Finset.sup_mono hst
  dsimp [cant, Melody.reverse]
  split
  · exact le_rfl
  exact div_le_div_of_nonneg_right ((len _).profile_monic (Sb.ofLE_monic p) _)
    (scale_pos ..).le

end

omit [GenericKit] in
lemma quota_pos (r : Station I l y) (A i) : 0 < r.quota ⊤ A i := by
  unfold Station.quota; positivity

lemma Funding.union {u K L : ℝ} {s t : Finset (r.poses A i)} [DecidableEq (r.poses A i)]
    (hs : Funding f b u K s) (ht : Funding f b u L t) :
    Funding f b u (K+L) (s ∪ t) := by
  constructor
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (hs.where_ x) (ht.where_ x)
  rw [add_mul]
  refine le_trans ?_ (add_le_add hs.cost ht.cost)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (quota_pos ..).le
  exact_mod_cast Finset.card_union_le s t

def model (hz : ∀ i, 0 < b.z A i) {ν : ℝ} (hv : 0 ≤ ν) : Melody :=
  Melody.boxSong hz (mul_nonneg hv (b.area_nonneg A))

lemma Coupons.pitches {j} (h : Coupons f b U A j) (hz : ∀ i, 0 < b.z A i) :
    ∀ {u} (hu : 0 < u), ∀ {c d ν : ℝ} (hv : ν ∈ Set.Ioo 0 1),
      c < j → 0 < d → ∃ K, ∀ᶠ i in U.f, ∃ s : Finset (r.poses A i),
      Funding f b u K s ∧ ∀ (e : f.Single), ∀ w ≥ u*c, ∀ x ≤ c,
        (model hz hv.1.le).pitch (x-d) ≤ (cant e s hu w c).pitch x := by
  classical
  intro u hu c d ν hv hc hd
  let m := model hz hv.1.le
  let T := Set.Icc (d/2) c
  have mesh (g : Finset T) : ∃ K, ∀ᶠ i in U.f, ∃ s : Finset (r.poses A i),
      Funding f b u K s ∧ ∀ (e : f.Single), ∀ w ≥ u*c, ∀ x ∈ g,
        m.pitch (x.1 - d/4) ≤ (cant e s hu w c).pitch x.1 := by
    induction g using Finset.induction_on with
    | empty =>
      exact ⟨0, Eventually.of_forall (fun _ => ⟨∅,⟨by simp, by simp⟩, by simp⟩)⟩
    | @insert x g _ ih =>
      have ha : 0 < x.1-d/4 := by linarith [x.2.1]
      obtain ⟨a,hl,hr⟩ := exists_between (show x.1-d/4 < x.1 by linarith)
      obtain ⟨L,xe⟩ := h hu ha hl hr (x.2.2.trans_lt hc) ν hv
      obtain ⟨K,se⟩ := ih
      refine ⟨L+K, ?_⟩
      filter_upwards [xe,se] with i xe se
      obtain ⟨t,tf,th⟩ := xe
      obtain ⟨s,sf,sh⟩ := se
      refine ⟨t ∪ s, tf.union sf, ?_⟩
      intro e w hw y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · refine le_trans ?_ (cant_mono _ Finset.subset_union_left ..)
        apply cant_pitch _ _ hu hw (ha.trans hl).le hr y.2.2
        unfold m model
        rw [Melody.boxPitch]
        exact th e _ ((mul_le_mul_of_nonneg_left y.2.2 hu.le).trans hw)
      exact (sh e w hw y hy).trans (cant_mono _ Finset.subset_union_right ..)
  let ball (x : T) := Set.Ioo x.1 (x.1+d/2)
  have cv : Set.Icc d c ⊆ ⋃ x, ball x := by
    rintro y ⟨hy,yc⟩
    have hy' : y-d/4 ∈ T := ⟨by linarith, by linarith⟩
    apply Set.mem_iUnion.mpr
    refine ⟨⟨_,hy'⟩, ?_⟩
    exact show y ∈ Set.Ioo (y-d/4) _ from ⟨by linarith, by linarith⟩
  obtain ⟨g,cv⟩ := isCompact_Icc.elim_finite_subcover ball (fun _ => isOpen_Ioo) cv
  obtain ⟨K,e⟩ := mesh g
  refine ⟨K, ?_⟩
  filter_upwards [e] with i se
  obtain ⟨s,sf,sh⟩ := se
  refine ⟨s,sf,?_⟩
  intro e w hw x xc
  rcases le_total x d with hx|hx
  · rw [Melody.first _ (sub_nonpos.mpr hx)]
    exact Melody.nonneg _ _
  obtain ⟨y,hy,yx,xy⟩ := Set.mem_iUnion₂.mp (cv ⟨hx,xc⟩)
  exact (m.mono (show x-d ≤ y.1 - d/4 by linarith)).trans
    ((sh e w hw y hy).trans (Melody.mono _ yx.le))

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
