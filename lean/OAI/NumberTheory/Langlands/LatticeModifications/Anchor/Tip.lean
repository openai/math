module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Tube

/-!
# From literal chords to tube interpolation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

open Filter _root_.Topology Bay
namespace Anchor
variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]

variable {r : Station I l y} {A : Badges} {U : UFrame I}
  (c : Capsule C (r.poses A)) (hc : c.Valid U) (v : Viewport U)
  (z : A.slots) (w : S.clock.Panel → ℝ)

/-- A bound to be interpolated along positive depths.
Test sites are in `E`; coverage priced `b`. -/
def Tested (a : (c.sound v).Pic (c.bus v)) (E : Set (Σ i, r.poses A i)) (b : ℝ) : Prop :=
  (c.book hc v).book.surface.Covers a (r.Home U A ∩ U.sees E) (fun _ => b)

/-- Satellite target lies in middle tube and the two concentric tubes
are contained in E and G. -/
def Arms (E G : Set (Σ i, r.poses A i)) (u t s : ℝ) (i) (P : r.poses A i) : Prop :=
  let q := (r.v i).quake z
  ∃ b, q.Contact w (v.width i * t) b ((P.pair z).string false) ∧
    ∀ Q, Wobble z P Q →
      (q.Contact w (v.width i * u) b ((Q.pair z).string false) → ⟨i,Q⟩ ∈ E) ∧
      (q.Contact w (v.width i * s) b ((Q.pair z).string false) → ⟨i,Q⟩ ∈ G)

/-- Interpolate bounds through concentric tubes at positive depths. -/
def Tip : Prop :=
  ∀ ⦃a E G b d⦄, Tested c hc v a E b → Tested c hc v a G d →
  ∀ ⦃u t s : ℝ⦄, 0 < u → u < t → t < s →
    ∀ ⦃x⦄, x ∈ r.Home U A →
        (∀ᶠ p in x.f, Arms v z w E G u t s p.1 p.2) →
        (c.book hc v).book.surface.bears a x ((1 - (t-u)/(s-u))*b + (t-u)/(s-u)*d)

variable {c hc v z w} {a : (c.sound v).Pic (c.bus v)}

lemma Tip.soft (tip : Tip c hc v z w)
    (hw : S.clock.Native p ((y z).order false) w)
    {E G b d}
    (h₁ : Tested c hc v a E b) (h₂ : Tested c hc v a G d)
    {u t s : ℝ} (h : 0 ≤ u) (hut : u < t) (hts : t < s)
    {x} (hx : x ∈ r.Home U A)
    (ar : ∀ᶠ p in x.f, Arms v z w E G u t s p.1 p.2) :
    (c.book hc v).book.surface.bears a x ((1 - (t-u)/(s-u))*b + (t-u)/(s-u)*d) := by
  let g (m : ℝ) := (1 - (t-m)/(s-m))*b + (t-m)/(s-m)*d
  have nz : s-u ≠ 0 := sub_ne_zero.mpr (hut.trans hts).ne'
  have cg : ContinuousAt g u := by unfold g; fun_prop (disch := assumption)
  apply (c.book hc v).book.surface.close'
  intro f hf
  obtain ⟨m, hm, lo⟩ := (((cg.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (lt_mem_nhds (show f < g u from hf))).and (Ioo_mem_nhdsGT hut)).exists
  apply Surface.bears.down _ (show f < g m from hm).le
  apply tip h₁ h₂ (h.trans_lt lo.1) lo.2 hts hx
  filter_upwards [ar] with p hp
  obtain ⟨o,k,c⟩ := hp
  refine ⟨o,k,fun Q m => ⟨fun near => (c Q m).1 (near.down ?_ hw), (c Q m).2⟩⟩
  exact mul_le_mul_of_nonneg_left lo.1.le (v.width_pos _).le

lemma Tip.chord
    (tip : Tip c hc v z w)
    {T k} {g : ∀ i, ℝ → r.poses A i → ℝ} {fee : ℝ → U.Sky (r.poses A) → ℝ}
    (hw : S.clock.Native p ((y z).order false) w)
    (tube : ∀ᶠ i in U.f, Bay.Tube z w T k (v.width i) (g i))
    (limit : ∀ t ∈ Set.Icc 0 T, HomeLimit (fun i => g i t) (fee t))
    {u t s : ℝ} (hu : 0 ≤ u) (hut : u < t) (hts : t < s) (hs : s ≤ T)
    {h : ℝ} (hh : 0 ≤ h)
    (left : (c.book hc v).book.surface.Covers a (r.Home U A) (fee u))
    (right : (c.book hc v).book.surface.Covers a (r.Home U A) (fun x => fee s x - h)) :
    (c.book hc v).book.surface.Covers a (r.Home U A) (fun x => fee t x - (t-u)/(s-u)*h) := by
  intro x hx
  have us : u < s := hut.trans hts
  have uT := us.le.trans hs
  have mt : t ∈ Set.Ioo 0 T := ⟨hu.trans_lt hut,hts.trans_le hs⟩
  have ls : s ∈ Set.Ioc 0 T := ⟨mt.1.trans hts,hs⟩
  have l := limit u ⟨hu,uT⟩
  have m := limit t ⟨mt.1.le,mt.2.le⟩
  have r' := limit s ⟨ls.1.le,hs⟩
  let k' := (t-u)/(s-u)
  have k'0 : 0 < k' := div_pos (sub_pos.mpr hut) (sub_pos.mpr us)

  apply (c.book hc v).book.surface.close'
  intro f hf
  rcases le_or_gt f (fee u x) with h | lo
  · exact (left x hx).down h
  have hi : f + k'*h < fee t x := lt_sub_iff_add_lt.mp hf
  let b := f + k'*h - k*t
  let E : Set (Σ i, r.poses A i) := {p | b+k*u ≤ g p.1 u p.2}
  let G : Set (Σ i, r.poses A i) := {p | b+k*s ≤ g p.1 s p.2}
  have he : Tested c hc v a E (b+k*u) :=
    fun y hy => (left y hy.1).down (ge_of_tendsto (l y hy.1) hy.2)
  have hg : Tested c hc v a G (b+k*s-h) :=
    fun y hy => (right y hy.1).down (sub_le_sub (ge_of_tendsto (r' y hy.1) hy.2) le_rfl)
  have eq : f = (1-k')*(b+k*u)+k'*(b+k*s-h) := by
    dsimp [b]
    have : k'*(s-u)=t-u := div_mul_cancel₀ _ (sub_ne_zero.mpr us.ne')
    linear_combination -k*this
  rw [eq]
  apply tip.soft hw he hg hu hut hts hx
  filter_upwards [x.tendsto.eventually tube,
    (l x hx).eventually (gt_mem_nhds lo), (m x hx).eventually (lt_mem_nhds hi)]
    with ⟨i,P⟩ tub pg pk
  change g i u P < f at pg
  change f + k'*h < g i t P at pk
  have win : g i 0 P < g i t P :=
    (tub.baseline u ⟨hu,uT⟩ P).trans_lt (pg.trans
      ((le_add_of_nonneg_right (mul_nonneg k'0.le hh)).trans_lt pk))
  obtain ⟨step,start,C,nc,through⟩ := tub.axis t mt P win
  have base : b ≤ g i 0 P := sub_le_iff_le_add.mpr (pk.le.trans step)
  refine ⟨C,nc,fun Q w => ⟨fun h' => ?_, fun h' =>
    (add_le_add_left base (k*s)).trans (through s ls Q w h')⟩⟩
  change b + k*u ≤ g i u Q
  refine (add_le_add_left base (k*u)).trans ?_
  rcases hu.eq_or_lt with e | pos
  · rw [← e,mul_zero,add_zero]
    exact start Q w
  exact through u ⟨pos,uT⟩ Q w h'

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
