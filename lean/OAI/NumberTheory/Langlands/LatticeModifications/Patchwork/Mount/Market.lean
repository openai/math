module

public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Embroidery
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Fuel.Boost
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Nib
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Fee

/-!
# Marker prices in the arity-change comparison

`Fit.marker_price` uses the price certificate at the full deck (all three
lanes). At any of the five stations, for marked inventory words the
marker's price matches the boost of the fastest, on every ordinary word
between base and base-with-dust. And one uses the *same* marker badge
for all those terms.

Here 'marker's price' is precisely that station's scale unit; can even
be read per record. The badge labeling convention is Easel's; thus this
doesn't follow just by applying the full deck's (legacy) marking rule!
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Mount

open Filter Finset Supply Vacuum Easel AssayRun Emission

private lemma marked_slots {S : Scheme} {T : Tray} {d : Draft} {A : Tokens}
    {m : Marker} {B : Badges}
    (mk : T.kit.Marked A m) (ms : m.slots = S.face.slots)
    (lo : S.base d A ⊆ B) (hi : B ⊆ S.base d A ∪ (S.dust d A).biUnion id) :
    B.slots = {S.col.1} ∧
    (T.shelf S.face).First S.col.1 B (S.tag d (m.token S.col.1)) := by
  obtain ⟨a,b,c⟩ := Scheme.mark_first d mk ms
  let tag := S.tag d (m.token S.col.1)
  have key x (hx : x ∈ B) : x.slot = S.col.1 ∧ (x ≠ tag → T.lags x tag) := by
    rcases mem_union.mp (hi hx) with g|g
    · exact ⟨Scheme.base_slot g,c x g (Scheme.base_slot g)⟩
    obtain ⟨Y,y,g⟩ := mem_biUnion.mp g
    obtain ⟨z,hz,eq,lag⟩ := Scheme.grain_lag (T := T) y x g
    refine ⟨eq.trans (Scheme.base_slot hz),fun _ => ?_⟩
    rcases eq_or_ne z tag with rfl|n
    · exact lag
    exact Tray.lags_iff.mpr ((Tray.lags_iff.mp lag).trans
      (Tray.lags_iff.mp (c z hz (Scheme.base_slot hz) n)))
  exact ⟨Subset.antisymm
    (image_subset_iff.mpr fun x g => mem_singleton.mpr (key x g).1)
    (singleton_subset_iff.mpr (mem_image.mpr ⟨tag,lo a,b⟩)),
    lo a,b,fun x hx _ => (key x hx).2⟩

variable {I Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {K : Ac.{0}} [Tensor K] {T : Theme I} {U : UFrame I} {p : Mount U}
    {x : Years K T} {m n k : T.Records} {w : Fibres x} {vol : (Col → ℝ) → ℝ}
    {d : Deck U} {r : I → RateCard} {q : Gears} {s : I → Schedule c}

theorem Fit.marker_price
    (a : p.Fit x m n r w vol d k)
    (h : p.Stitch x m n r w vol)
    (rate : ∀ i, r i = (Fuel.mk c.totalDim q).rates (s i) (p.all.tray i))
    (market : Marketable p.all n q s) :
    ∀ᶠ j in U.f,
    let L := design p.all j
    ∀ᶠ i in L.f,
    ∀ A ⊆ (k i).tray.kit.tokens, ∀ μ : Marker, μ.slots = p.F.slots →
      (k i).tray.kit.Marked A μ →
      let base := p.scheme.base (p.draft i) A
      ∀ B : Badges, base ⊆ B →
        B ⊆ base ∪ (p.scheme.dust (p.draft i) A).biUnion id →
        let v := fun z => p.scheme.tag (p.draft i) (μ.token z)
        B.slots = μ.slots ∧
        B ⊆ L.pool ∧ L.First i B v ∧
        (∀ z ∈ B.slots, ∀ b ∈ B.atSlot z, b ≠ v z → L.faster (v z) b) ∧
        (k i).scale.unit μ = L.gauge i q B (s i) v := by
  filter_upwards [market, p.all.epoch.eventually_iff.mp
    (h.records.and (a.seam.broad.and (a.seam.factors.and a.legible)))] with j M goods
  intro L
  filter_upwards [M, goods] with i mi g
  obtain ⟨recs,broad,factors,legible⟩ := g
  intro A sub μ ms mk base B lo hi v
  obtain ⟨slots,first⟩ := marked_slots (S := p.scheme) (d := p.draft i)
    ((Kit.marked_iff (Tray.kit_mono recs.2.2.2.1.names broad.sub) sub).mp mk)
    ms lo hi
  have slots' : B.slots = μ.slots := slots.trans ((ms.trans p.scheme.face_slots).symm)
  have fit : B ⊆ L.pool := by
    have eq : (n i).tray.badges = L.pool := mi.badges
    rw [← eq]
    refine hi.trans ((union_subset (legible.base sub) ?_).trans (Tray.badges_mono broad.sub))
    exact biUnion_subset.mpr fun Y y => mem_powerset.mp (legible.dust sub y)
  have heads z (hz : z ∈ B.slots) : v z ∈ B.atSlot z ∧
      ∀ b ∈ B.atSlot z, b ≠ v z → L.faster (v z) b ∧ L.speed i b < L.speed i (v z) := by
    rw [slots,mem_singleton] at hz
    subst z
    refine ⟨Badges.mem_atSlot.mpr ⟨first.1,first.2.1⟩,fun b hb ne => ?_⟩
    obtain ⟨bB,eq⟩ := Badges.mem_atSlot.mp hb
    exact mi.faster _ (fit bB) _ (fit first.1) (first.2.2 b bB eq ne)
  refine ⟨slots',fit,fun z hz => ⟨(heads z hz).1, fun b hb ne => ((heads z hz).2 b hb ne).2⟩,
    fun z hz b hb ne => ((heads z hz).2 b hb ne).1,
    Loupe.marker_of _ _ _ slots'.symm fun z hz => ?_⟩
  rw [slots'] at hz
  have mem := Marker.token_mem hz
  rw [factors _ (sub (mk.subset mem)) (mark mem)]
  change (r i).rate (v z) = _
  rw [rate,Fuel.rates_rate]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Mount
