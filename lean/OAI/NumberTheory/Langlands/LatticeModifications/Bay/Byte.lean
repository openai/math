module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Rim
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Rotation
import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Ore
import OAI.NumberTheory.Langlands.LatticeModifications.ProvincePaint

/-!
# The bite

Annual high tide also transports a nibble: shorten its clip if
necessary to express it as a link price difference. Invoke at a
lot compatible with the rotation data; solid pieces supply it even
if there are additional badges of arbitrary widths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Filter Supply Worth Anchor Custodian

/-- Tiny pieces eventually don't straddle any given mask boundary. -/
lemma tiny_mono {A : Type*} [GeneralizedBooleanAlgebra A] (x : A) :
    ∀ᶠ a in Mask.tiny, a ≤ x ∨ Disjoint x a := by
  classical
  rw [Mask.eventually_tiny]
  intro y
  let p : Finpartition (y ⊓ x) := ⊤
  rw [Mask.eventually_bits]
  have h : y ⊓ x ≤ y := inf_le_left
  filter_upwards [eventually_le_atBot (p.extendOfLE h)] with q hq a ha
  obtain ⟨b,hb,le⟩ := hq ha
  rcases p.mem_parts_or_eq_sdiff_of_mem_extendOfLE h hb with hb | rfl
  · exact Or.inl (le.trans ((p.le hb).trans inf_le_right))
  · right
    intro z hx hz
    exact disjoint_sdiff_self_right (le_inf (hz.trans (q.le ha)) hx) (hz.trans le)

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {H : Fleet R p}
variable {s : Spire l}

omit [GenericKit.{0}] [VelocityKit.{0}] in
lemma tiny_piece (Ω : Worth.Mask S) :
    ∀ᶠ a in Mask.tiny, 0 < mass Ω a → Ω ⊓ a = a := by
  filter_upwards [tiny_mono Ω] with a ha hpos
  rcases ha with le|dis
  · exact inf_eq_right.mpr le
  · rw [mass, dis.eq_bot] at hpos
    simp at hpos

variable [Serre.Available.{0}]

section
variable {fit : l.Quake → Prop} {d : Ride H fit} {A : Badges}
  {g : d.I → Mirror.Gear} {b : Custodian.Books g} {k : d.Train g b}

lemma Tide.nibble {stays : ∀ i, s.Stays (d.r.v i)} {e : A.slots = s.slots}
    {L : Link.Patch l} {j t D δ ε a h : ℝ} {n : ℕ} {Ω : Worth.Mask S}
    (w : Tide (A := A) (fun i => (stays i).both e) k (j*t))
    (hx : L.base = s.x) (hy : L.arm = s.y) (hw : L.w = s.w)
    (hn : L.Nibble H D δ j ε Ω t a n) (around : L.Around D δ d.r A)
    (ht : 0 < t) (hh : 0 < h) (hj : h ≤ j) (ha : h*t ≤ a) :
    (h*t) * area Ω * (L.volume j - ε) ≤
      (d.journal (fun i => (stays i).both e) k).gain (link s Ω (j-h) t) (link s Ω j t) := by
  have hclip :
      a * (d.r.s0.sigma A * area Ω * (L.volume j - ε)) ≤
        clip (d.poster (fun i => (stays i).both e) w.valid (link s Ω j t)) ⊥ a := by
    refine hn.clip_le (round d) (legitimate w.sub) around w.valid d.v d.width
      (w.rise.base.shelf A w.sub).rich ?_
    rw [hx, hy, hw]
    exact w.inlet (hh.le.trans hj) ht.le n
  have ht' := mul_pos hh ht
  rw [show d.r.s0.sigma A = 1 from d.t.sigma A, one_mul] at hclip
  rw [mul_assoc, ← w.link_clip (hh.le.trans hj) ht.le hh.le hj, mul_comm (h*t),
    ← le_div_iff₀ ht']
  refine le_trans ?_ (clip_div_anti _ _ ht' ha)
  exact (le_div_iff₀' (ht'.trans_le ha)).mpr hclip

end

def Snacks (H : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ L : Link.Patch l, L.Fit → L.Rational → L.Bite H

open PIT
variable {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {I : Type} {U : UFrame I} {M : Machine I} {q : Lamps M} {h : Holders q}
  {b : Books h.gears} {P : Parade H t b}

theorem bite (bas : Bases H l) (snacks : Snacks H l)
    {Ω : Worth.Mask S} {e : Eagle s Ω} {r : PIT.Station I}
    {D : Deck r.U} {z : Booklet h b s.Pair} {paint}
    (g : P.Display r D z) (turn : Turn t r.F e paint) :
    Bite r D e paint z := by
  intro x j hx hj hw ε hε tc htc
  obtain ⟨_,o⟩ := g.ready.days.exists
  obtain ⟨u,δ,hδ,hδ',fit,ap,hv⟩ :=
    margin turn o.fits.legal g.prints.sub g.prints.slots g.stays hx hj hw (half_pos hε)
  let L := lot t s u ((1-δ) • x)
  obtain ⟨d,hd,hs⟩ := seam s
  have b := snacks L fit (lot_rational turn.valid) d hd j ⟨hj,ap⟩ _ (half_pos hε) tc htc
  refine ⟨δ,hδ,hδ',?_⟩
  filter_upwards [tiny_piece Ω, b] with a ea b ha
  obtain ⟨δ',hd',t',⟨ht',htc'⟩,s₀,hs₀,n,hn⟩ := b
  obtain ⟨h,hh,hle⟩ := exists_between (lt_min hj (div_pos hs₀ ht'))
  obtain ⟨hhj,hhs⟩ := lt_min_iff.mp hle
  refine ⟨t',h,ht',htc',hh,hhj,?_⟩
  filter_upwards [tide bas g.prints g.ready (mul_nonneg hj.le ht'.le)] with i hi A hA solid
  obtain ⟨o,ez,w⟩ := hi A hA
  have har : L.Around d δ' o.ride.r A := around fit g.stays hs hd'.le ez solid o.lane
  rw [g.prints.reg_day o hA]
  have hv' : e.O.gross (paint (x,j)) - ε ≤ L.volume j - ε/2 := by
    change _ < L.volume j at hv
    linarith only [hv]
  refine (mul_le_mul_of_nonneg_left hv' (mul_nonneg (mul_nonneg hh.le ht'.le) ha.le)).trans ?_
  unfold mass
  rw [ea ha]
  exact w.nibble rfl rfl rfl hn har ht' hh hhj.le ((le_div_iff₀ ht').mp hhs.le)

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
