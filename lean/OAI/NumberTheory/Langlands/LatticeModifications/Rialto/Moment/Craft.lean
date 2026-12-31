module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.API
public import OAI.NumberTheory.Langlands.AG.Cup.Atom
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Sail
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Gallery.Ensign
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Reflection
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Sends

/-!
# Proving marker moment transfer criterion
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open Wall AG Filter

variable {R : Roster} {S : Shape R}

section
variable {σ : Type} [Finite σ]
variable {P : Pattern S.Panel} {m₀ m : Brocade S} {A : Ordnance S} {d : Dial S σ}
  {u : S.Panel → σ → ℝ} {c₀ : m₀.Seal A.D} {c : m.Seal A.D} {n : ℕ+}

private lemma healthy (epoch : A.Epoch) (hd : d.Valid) (Y : A.Rig) :
    ((A.alcove d).q Y).Healthy :=
  (Ordnance.chamber_valid epoch.body hd).healthy epoch.body (X := Y.cell) True.intro

private lemma Kit.crossing (h : Kit P m₀ m A d u c₀ c n) (epoch : A.Epoch) :
    Crossing P m₀ m A d u c₀ c n := by
  refine ⟨h.sound, h.form, h.dial, h.lifts, ?_⟩
  intro U X fee hm
  have coin := h.trade.coin hm
  have : Nonempty A.Rig := ⟨X⟩
  have : IsDirectedOrder A.Rig := ⟨epoch.armed.upper⟩
  obtain ⟨Y, ⟨b⟩, ⟨a, t, eq, ha, hz⟩, ⟨v, w, hw, hv, hz'⟩, high⟩ :=
    ((eventually_ge_atTop X).and
      ((h.folded U coin).and ((h.inset U coin).and (h.thin.eventually h.trade coin)))).exists
  have hy := healthy epoch h.dial Y
  exact ⟨Y, b, a, v, ha, h.trade.unique hv (h.trade.up b hm),
    ⟨t, eq, hz⟩,
    ⟨w, hy.full.eCost_inj (h.bare.unique hw ha), hz'⟩,
    high hy v hv⟩

omit [Finite σ] in
private lemma budget {f : Fan S} {F : A.Fort f} (lift : ∀ i, (F.X i).Lift)
    (hd : d.Valid) :
    ∃ t, Gallery.Funds d t F := by
  have := hd.nonempty
  have valid := hd.valide (x := 1) (fun _ => zero_le_one) one_ne_zero
  have all : ∀ᶠ t : ℝ in atTop, ∀ j, 2 ≤ f.speed j * S.widthGap (t • d.width 1) j := by
    refine eventually_all.mpr fun j => ?_
    have pos := mul_pos (Gallery.speed_pos f j) (valid.widthGap_pos j)
    filter_upwards [eventually_ge_atTop (2 / (f.speed j * S.widthGap (d.width 1) j))]
      with t ht
    rw [Shape.widthGap_smul, mul_left_comm]
    exact (div_le_iff₀ pos).mp ht
  obtain ⟨t, ht, gap⟩ := ((eventually_gt_atTop 0).and all).exists
  refine ⟨t, ht.le, fun i => (lift i).horiz, fun i => ?_⟩
  simpa only [map_smul] using (lift i).plus (valid.smul ht) gap

end

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  [Good (Space.pt R.k)]
variable [ChartDimAPI R.k] [Cup.API R.k] [ECyAPI R.k]

theorem reel (sound : Counter.Battalion.SoundDzeroAPI.{1}) : ReelAPI S := by
  constructor
  · intro P m₀ m A σ _ d u c₀ c n ν h epoch forge bal priced
    exact (h.crossing epoch).prize epoch.armed (forge.paid bal)
      (fun Y => Counter.waxy _ (forge.minted bal Y)) priced
  · intro P m₀ m A σ _ d u c₀ c n ν f h epoch F vetted pennant lift bal priced
    obtain ⟨t, funds⟩ := budget lift h.dial
    exact (h.crossing epoch).sail vetted.solid (vetted.paid bal) funds
      (funds.canopy vetted.solid h.dial h.lifts sound pennant)
      (fun i => Counter.waxy _ (vetted.minted bal i))
      S.panelDim f.speed (fun j => (Ribbon.xi S j, 0)) (fun _ => rfl) priced

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
