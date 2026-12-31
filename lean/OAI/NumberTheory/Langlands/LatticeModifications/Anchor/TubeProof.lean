module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Spike
public import OAI.NumberTheory.Langlands.LatticeModifications.AnchorRadial
import OAI.NumberTheory.Langlands.LatticeModifications.Mist

/-!
# Proof of tube interpolation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

open Filter FieldSetup.Scope FieldSetup.Scope.Quake Tags.String
namespace Anchor

variable {r : Station I l y} {A : Badges} {U : UFrame I} {v : Viewport U}

private lemma movePair {q : l.Quake} (o : q.shape.Ordinary)
    {m : ℕ} {x z : q.Pair} (e : z.label = x.label)
    (near : Synch ((m:ℝ)+1)⁻¹ (x.string false) (z.string false))
    (xt : x.Tier m) (xa : x.Anchored ((m:ℝ)+1)⁻¹ m) :
    z.Tier m ∧ z.Anchored ((m:ℝ)+1)⁻¹ m := by
  have n (s) := (ordinary_pair o x false s).synch (ordinary_pair o z false s) near
  refine ⟨⟨e.symm ▸ xt.label,
    fun s => ((n s).bounded_iff (by positivity)).mp (xt.bound s)⟩, fun s => ⟨?_,?_⟩⟩
  · intro j; obtain ⟨i,k,a⟩ := (xa s).1 j; exact ⟨i,k,((n s).symm.lat j).trans a⟩
  · intro j; obtain ⟨i,k,a⟩ := (xa s).2 j; exact ⟨i,k,((n s).symm.aux j).trans a⟩

variable {z : A.slots} {w : S.clock.Panel → ℝ}

private lemma moveQuay
    (macro' : ∃ b > 0, ∀ᶠ i in U.f, b ≤ v.width i)
    (o : (y z).Ordinary) (hw : S.clock.Native p ((y z).order false) w)
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ i in U.f,
    ∀ P Q, Bay.Wobble z P Q → r.Quay A m i P →
      ((r.v i).quake z).Contact w (v.width i*t)
        ((P.pair z).string false) ((Q.pair z).string false) →
      r.Quay A m i Q := by
  obtain ⟨b,pos,width⟩ := macro'
  let arr := (y z).arr false
  let s := arr.boxSpeed p w
  have f (j) : 0 < s j := (arr.boxSpeed_fast p.property.pos hw).pos j
  have m : ∀ᶠ m : ℕ in atTop, ∀ j, ((m:ℝ)+1)⁻¹ ≤ s j * (b*t) := by
    rw [eventually_all]
    intro j
    exact (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).eventually
        (ge_mem_nhds (mul_pos (f j) (mul_pos pos ht)))
  filter_upwards [m] with m d
  filter_upwards [width] with i width
  intro P Q wob qp con
  have near : Synch ((m:ℝ)+1)⁻¹ ((P.pair z).string false) ((Q.pair z).string false) :=
    (link_iff.mpr con).mono fun j => (d j).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right width ht.le) (f j).le)
  obtain ⟨a,b⟩ := movePair o wob.label near (qp.1.tier z) (qp.2 z)
  refine ⟨⟨fun k => ?_, ?_⟩, fun k => ?_⟩
  · by_cases e : k = z
    · subst k; exact a
    · rw [wob.rest k e]; exact qp.1.tier k
  · intro g hg; rw [wob.offset]; exact qp.1.inside g hg
  · by_cases e : k = z
    · subst k; exact b
    · rw [wob.rest k e]; exact qp.2 k

open Wall

lemma hasSpike [MatchAPI] (box : Scene.BoxChordAPI)
    (macro' : ∃ b > 0, ∀ᶠ i in U.f, b ≤ v.width i)
    (neutral : Neutral l.perm ((y z).profile false).word)
    (o : (y z).Ordinary) (hw : S.clock.Native p ((y z).order false) w) :
    Spike r v z w := by
  intro u t s hu hut hts n
  obtain ⟨m,mn,ok⟩ := ((eventually_ge_atTop n).and (moveQuay (r := r) macro' o hw hu)).exists
  refine ⟨m,?_⟩
  filter_upwards [ok] with i ok
  intro rain votes H ε fc E G P a b p arms ea gb
  have pm := p.mono mn
  obtain ⟨d,est,day⟩ := fc.daymap le_rfl
  obtain ⟨x,c,arms⟩ := arms
  have width := v.width_pos i
  let near (j) (Q : r.poses A i) :=
    ((r.v i).quake z).Contact w (v.width i * j) x ((Q.pair z).string false)
  have move Q (wob : Bay.Wobble z P Q) (h : near u Q) : r.Quay A m i Q :=
    ok P Q wob pm (Tags.String.Contact.trans (Tags.String.Contact.symm
      (c.down (mul_le_mul_of_nonneg_left hut.le width.le) hw)) h)
  have est' Q (q : r.Quay A m i Q) {y₀} (le : y₀ ≤ rain Q) : y₀ - ε*H ≤ d Q := by
    have k := (abs_le.mp (est Q q.1.mark)).1
    linear_combination le + k
  have us := hut.trans hts
  have le := mul_le_mul_of_nonneg_left us.le width.le
  let k := (t-u)/(s-u)
  have mid : (1-k)*(a-ε*H)+k*(b-ε*H) ≤ d P := by
    apply Gale.Daymap.radial box day le_rfl (z := z) (b := x) o neutral hw
      (mul_pos width hu) le
    · intro Q wob h
      have q := move Q wob h
      exact ⟨q.1.mark,est' Q q (ea Q q ((arms Q wob).1 h))⟩
    · intro Q wob h
      have q := move Q wob (h.down le hw)
      exact est' Q q (gb Q q ((arms Q wob).2 h))
    · have p := sub_pos.mpr us
      exact ⟨(div_pos (sub_pos.mpr hut) p).le,
        (div_le_one p).mpr (sub_le_sub hts.le le_rfl)⟩
    · have h : (1-k)*(v.width i*u)+k*(v.width i*s)=v.width i*t := by
        have : k*(s-u)=t-u := div_mul_cancel₀ _ (sub_ne_zero.mpr us.ne')
        linear_combination v.width i * this
      rw [h]; exact c
  have j := (abs_le.mp (est P pm.1.mark)).2
  change (1-k)*a+k*b ≤ _
  linear_combination mid + j

theorem tubeChordAPI [MatchAPI] [BeaconAPI.{0}] (box : Scene.BoxChordAPI) : TubeChordAPI where
  tubeRules hv hs _ gales :=
    tubeRules_of_spike hs gales fun _ _ => hasSpike box hv

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
