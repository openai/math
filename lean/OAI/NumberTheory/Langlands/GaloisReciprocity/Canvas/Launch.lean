module

public import OAI.NumberTheory.Langlands.PortPiece

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Level
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Workshop
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Law
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.BasicEnergy

/-!
# Launch

Budget and supply: the geometry of a prepared scene down to a
launch condition (before checking the Angular frame properties).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Angular Tiles FundamentalCurve LieQuotient Real _root_.Filter

variable {B : Base} {Ω : Tower B}
  {S : Song Ω.K} {q : LieQuotient Ω.K} {h : Nat.Primes → Ω.K}
  {c : Backdrop Ω}

open scoped Meridian
variable [B.Valid] [Ω.Valid] [HaveLeaf]
variable {C : Score S} {m : ℕ} {T : ℝ}

variable [PeriodRings] {U : S.M.Book C.d} {E : GField}
variable {Q : Pitch.Geo → Prop}
variable {J : Static}

def mic (W : Climate J) : Rim.Mic J where
  mark {_A D} a := W.tag a.port (√(log (Nat.card D)))⁻¹

structure Outlet (Q : Pitch.Geo → Prop) (L : Level q h C U T c E)
    (F : Surface c.sky J) (W : Climate J) (v : ℝ) : Prop where
  sound : F.Sound
  excess : F.Excess
  sampling : F.Sampling
  pad : F.Pad
  climate : W.Valid
  deck : ∃ (b : MountOp J B.R) (A : Ω.Atlas) (D : LowDeck (c.seat A) b F),
    b.Valid ∧ A.Valid ∧ A.Unit ∧ D.Good
  kind (px : Pitch.Pixel c.sky) (hp : px.FiniteSpan) : Q ⟨_, _, F, px⟩
  law : Rim.Law F (mic W) U.rep S.border L.tag v

def Facilities (Q : Pitch.Geo → Prop) (S : Song Ω.K)
    (q : LieQuotient Ω.K) (h : Nat.Primes → Ω.K) : Prop :=
  ∀ (C : Score S) (U : S.M.Book C.d), ∃ v, ∀ {T c E} (L : Level q h C U T c E),
    ∃ (J : Static) (F : Surface c.sky J), ∃ W, Outlet Q L F W v

structure Launch (Q : Pitch.Geo → Prop) (L : Level q h C U T c E)
    (F : Surface c.sky J) (W : Climate J) (v : ℝ)
    (pnt : ℝ) (m : ℕ) : Prop extends Outlet Q L F W v where
  valid : S.Valid
  drums : Drums h
  meter : Meter C m T
  damped : C.Damped q (precision T)
  afford : v ≤ m
  primes (p : Nat.Primes) : m ≤ log p.val → c.sky.good p
  ribbon (r : Ribbon c.sky) : Band.PrimeLaw pnt r.D → Ribbon.Law m F r
  canopy : Leaf.Canopy q m
  ready : Ready m F W
  px (N) : m ≤ N → ∃ px, TruePixel q (mirror c) N px
  pntLaw : PNT.Sharp PNT.primes (split S q h) 2⁻¹ pnt

omit [PeriodRings] in
lemma px_available (q : LieQuotient Ω.K) :
    ∀ᶠ N in atTop, ∀ (c : Backdrop Ω) (_hf : q ≤ c.q), ∃ px, TruePixel q (mirror c) N px := by
  filter_upwards [Pitch.pricePixel q] with N hN c hf
  obtain ⟨px, h1, h2, h3⟩ := hN c hf
  refine ⟨px, h1, h2, fun z w hz he => (close_iff hf ..).mpr ?_⟩
  rw [Mirror.down_up, Mirror.down_up]
  exact h3 z w hz he

omit [PeriodRings] in
private lemma primes_big (q : LieQuotient Ω.K) :
    ∀ᶠ m : ℕ in atTop, ∀ p : Nat.Primes, m ≤ log p.val → good q p := by
  have hf : {p | ¬ good q p}.Finite := good_many q
  obtain ⟨t, ht⟩ := (hf.image (fun p => log p.val)).bddAbove
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop t)]
    with m hm p hp
  by_contra hb
  exact (ht (Set.mem_image_of_mem _ hb)).not_gt (hm.trans_le hp)

lemma launch (hch : PNT.ChebotarevLaw .sharp) (hr : Ribbon.Theorem)
    (hS : S.Valid) (hq : Heard S q) (hd : Drums h)
    (hl : HasLevels S q h) (hf : Facilities Q S q h)
    (C : Score S) :
    ∃ pnt, ∀ᶠ m in atTop, ∀ᶠ T in atTop,
      ∃ U c E, ∃ (L : Level q h C U T c E) (J : Static) (F : Surface c.sky J), ∃ W v,
        Launch Q L F W v pnt m := by
  obtain ⟨pnt, hp⟩ := split_pnt hch hq hd
  obtain ⟨u, hu⟩ := hr pnt
  obtain ⟨U⟩ := hS.admits.book C.d
  obtain ⟨v, hv⟩ := hf C U
  obtain ⟨N₀, hpx⟩ := eventually_atTop.mp (px_available q)
  refine ⟨pnt, ?_⟩
  filter_upwards [Meter.eventually C, tendsto_natCast_atTop_atTop.eventually (HaveScene.tiny Ω), HaveLeaf.canopy q, primes_big q,
    eventually_ge_atTop N₀,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop v)]
    with m hm htiny hcan hbig hm₀ hmu hmv
  filter_upwards [hm, tendsto_precision.eventually (C.damped hq), hl C U] with T hmet hD hL
  obtain ⟨c, E, L⟩ := hL
  obtain ⟨J, F, W, o⟩ := hv L
  refine ⟨U, c, E, L, J, F, W, v, o, hS, hd, hmet, hD, hmv, fun p hp => ?_,
    fun r hr => (hu F r hr o.sound).mono hmu, hcan,
    ⟨c.basicEnergy, htiny c, o.sound, o.excess, o.pad, o.climate⟩,
    fun N hn => hpx N (hm₀.trans hn) c L.fine, hp⟩
  change c.good p
  rw [L.primes]
  exact hbig p hp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
