module

public import OAI.NumberTheory.Langlands.LatticeModifications.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Mean
public import OAI.NumberTheory.Langlands.LatticeModifications.WindowOutput

/-!
# Relative pressure, as limit of the actual length gaps

Taking pressure of mixed offers is our numeric definition for
relative rank, in the upper bound. To check directly that
`pressure mix - pressure reference` agrees with a literal
relative pressure in windows, here we offer one net interpretation
via fixed-budget arrays then enlargement, same arrays
both sides. Even after taking expectation; this statement
uses an additive expectation.

In particular on shifts `-u`, `u ≥ 0`, these are **actual**
translations (lowering) relative to the target, equivalent to
paying the reference lattice plus u. Hence the left derivative of
pressure of the mix at `-u` used for rank really gives the
left derivative of relative pressure. The constant term
`pressure reference` does not affect this.

This lemma is not needed in our pressure proofs.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Program

open CategoryTheory.Langlands
open Filter PressureStat
open scoped Ac _root_.Topology

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p} {j : Program f U l y}

variable (j)
abbrev object (i : I) (e : f.Single) : e.C :=
  (j.cap (fun _ => e)).bus j.v i

def offer (b : j.price) (a : j.Sample) (i) (e : f.Single) : Sb (j.object i e) :=
  (a i).sup fun x => (j.cap (fun _ => e)).item j.v i x (b ⟨i,x⟩)

def excess (b c : j.price) (u : ℝ) (a : j.Sample) (i : I) (e : f.Single) : ℝ :=
  gap ((tau (j.v.width i * u) (j.object i e)).push (j.offer b a i e))
      (j.offer c a i e) / (j.v.width i * j.unit i)

variable {j} {b c : j.price}

private lemma item_lower {i} (e : f.Single) (x : j.poses i)
    {h u} (hi : j.v.width i * h ≤ j.v.W i) (hu : 0 ≤ u) :
    let I' := (j.cap (fun _ => e)).item j.v i x
    (tau (j.v.width i * u) (j.object i e)).push (I' h) = I' (h-u) := by
  dsimp only [Capsule.item]
  rw [lower_genTail hi (mul_nonneg (j.v.width_pos _).le hu), mul_sub]

private lemma item_mono {i} (e : f.Single) (x : j.poses i)
    {h k} (hi : j.v.width i * h ≤ j.v.W i) (le : k ≤ h) :
    let I' := (j.cap (fun _ => e)).item j.v i x
    I' k ≤ I' h := by
  have eq := item_lower e x hi (sub_nonneg.mpr le)
  dsimp only at eq ⊢
  rw [sub_sub_cancel] at eq
  rw [← eq]
  exact push_tau_le ..

private lemma fits {b} (hb : TierTop U j.tier b) (a : j.arrays) :
    ∀ᶠ i in U.f, ∀ x ∈ a.val i, j.v.width i * b ⟨i,x⟩ ≤ j.v.W i := by
  obtain ⟨n,_,ha⟩ := a.prop
  obtain ⟨H,hH⟩ := hb n
  filter_upwards [ha, UFrame.eventually_sites.mp hH, j.v.wide H] with i hi top wide x hx
  exact le_trans (mul_le_mul_of_nonneg_left (top x (hi.1 _ hx)) (j.v.width_pos _).le) wide

lemma offer_mix (hb : TierTop U j.tier b) (hc : TierTop U j.tier c)
    {u} (hu : 0 ≤ u) (a : j.arrays) :
    ∀ᶠ i in U.f, ∀ e : f.Single,
      (tau (j.v.width i * u) (j.object i e)).push (j.offer b a i e) ⊔ j.offer c a i e =
        j.offer (j.mix b c (-u)) a i e := by
  filter_upwards [fits hb a, fits hc a] with i hi hj e
  apply eq_of_forall_ge_iff
  intro z
  unfold offer
  rw [sup_le_iff, Mor.push_le_iff, Finset.sup_le_iff, Finset.sup_le_iff,
    Finset.sup_le_iff, ← forall_and]
  refine forall_congr' fun x => ?_
  rw [← forall_and]
  refine forall_congr' fun hx => ?_
  rw [← Mor.push_le_iff, item_lower e x (hi _ hx) hu]
  unfold mix
  rw [← sub_eq_add_neg]
  rcases le_total (b ⟨i,x⟩ - u) (c ⟨i,x⟩) with le | le
  · rw [max_eq_left le]
    exact ⟨And.right, fun g => ⟨le_trans (item_mono e x (hj _ hx) le) g, g⟩⟩
  · rw [max_eq_right le]
    refine ⟨And.left, fun g => ⟨g,le_trans (item_mono e x ?_ le) g⟩⟩
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ hu) (j.v.width_pos _).le)
      (hi _ hx)

variable {m : I → Statistic f.Single}

def meter (j : Program f U l y) (m : I → Statistic f.Single)
    (b : j.price) (a : j.arrays) :=
  limUnder U.f fun i => (m i).mean (j.length b a i)

lemma passed (h : j.Regular m b) (a : j.arrays) :
    Tendsto (fun i => (m i).mean (j.length b a i)) U.f (𝓝 (meter j m b a)) ∧
      meter j m b a ≤ j.pressure m b := by
  obtain ⟨r,hr,tr⟩ := h.reached a
  have eq : meter j m b a = r := tr.limUnder_eq
  rw [eq]
  exact ⟨tr,hr⟩

lemma passed_lim (h : j.Regular m b) :
    Tendsto (meter j m b) atTop (𝓝 (j.pressure m b)) := by
  refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc =>
    .of_forall fun a => ((passed h a).2.trans_lt hc)⟩
  obtain ⟨a,r,hr,tr⟩ := h.sharp _ hc
  filter_upwards [eventually_ge_atTop a] with a' ha
  refine hr.trans_le (le_of_tendsto_of_tendsto tr (passed h a').1 ?_)
  filter_upwards [h.boxed a, h.boxed a'] with i hi hj
  exact (m i).mono hi hj fun e => ((j.cap (fun _ => e)).cost_mono j.v b) ha i

lemma arrays_atTop (j : Program f U l y) : (atTop : Filter j.arrays).NeBot := by
  have : Nonempty j.arrays := j.arrays_nonempty.to_subtype
  have : IsDirectedOrder j.arrays := ⟨j.arrays_directed.directed_val⟩
  infer_instance

theorem relative
    (hb : TierTop U j.tier b) (hc : TierTop U j.tier c)
    (hm : ∀ i, (m i).Additive)
    {u} (hu : 0 ≤ u)
    (h : j.Regular m (j.mix b c (-u))) (g : j.Regular m c) :
    ∃ z : j.arrays → ℝ,
      (∀ a : j.arrays, Tendsto (fun i => (m i).mean (j.excess b c u a i)) U.f (𝓝 (z a))) ∧
      Tendsto z atTop
        (𝓝 (j.pressure m (j.mix b c (-u)) - j.pressure m c)) := by
  refine ⟨_, ?_, (passed_lim h).sub (passed_lim g)⟩
  intro a
  refine ((passed h a).1.sub (passed g a).1).congr' ?_
  filter_upwards [h.boxed a, g.boxed a, offer_mix hb hc hu a] with i hi hj eq
  have e : j.excess b c u a i = j.length (j.mix b c (-u)) a i - j.length c a i := by
    funext x
    rw [excess,gap_eq,eq,sub_div]
    rfl
  rw [e]
  have box : Boxed (j.length (j.mix b c (-u)) a i - j.length c a i) := hi.add hj.neg
  exact sub_eq_iff_eq_add.mpr (by simpa only [arrayCost,sub_add_cancel] using hm i box hj)

end OAI.NumberTheory.Langlands.LatticeModifications.Program
