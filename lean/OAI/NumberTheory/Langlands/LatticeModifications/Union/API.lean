module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Foyer.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Invitation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union

open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT Oriel _root_.CategoryTheory

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}
  [Serre.Available.{0}]

namespace Foyer
variable (s : Foyer P I)

/-- A record at slit width d, as an arrow into the full ordinary record.
Positive-test syntax at a raw ribbon. -/
def Rune (o : Ribbon P.out S) (c : Seal.Mode) (w : s.seed) (y : ℚ) (d : ℝ)
    {X} (f : X ⟶ s.ord c w) : Prop :=
  Stern.Pos s.U s.G s.m c w (s.slit o y (s.H - d)) f

lemma rune_zero (b b' c w d) {X} (f : X ⟶ s.ord c w) :
    s.Rune b c w 0 d f ↔ s.Rune b' c w 0 d f := .rfl

lemma rune_full (b c w y) {X} (f : X ⟶ s.ord c w) :
    s.Rune b c w y s.H f ↔ Stern.Pos s.U s.G s.m c w (s.badge b y) f := by
  rw [Rune, sub_self, slit_start]

abbrev Takes {c : Seal.Mode} (z : (s.V c).C.Obj → ℂ) :=
  IsCharge (C := (s.V c).C.triCat) z

/-- Gap price on a full ribbon, no slit factor. -/
abbrev bonus (c : Seal.Mode) (w : s.seed) (b : Ribbon P.out S) (y : ℚ) :=
  Oriel.gap s.years s.U s.buttons (fun _ => S.clock.totalDim) c s.G s.m w (s.badge b y)

variable [Fintype ι]

/-- Joint quest succeeds. Records at slit widths add; full price by pieces. -/
structure Quest (o : ι → Ribbon P.out S) : Prop extends s.Pin o where
  active (c) (w : s.seed) : Stern.Active s.U s.G s.m c w
  ord_same (c) {w v : s.seed} : Oriel.Ordinary w → Oriel.Ordinary v →
    w.1.val.width = v.1.val.width → Nonempty (s.ord c w ≅ s.ord c v)
  record_full {c : Seal.Mode} (hc : c.up) (w) {y} (hy : 0 ≤ y) :
    ∃ X, ∃ f : X ⟶ _, s.Rune (Finset.univ.sup o) c w y s.H f
  cut {c w y d e Z} {f : Z ⟶ s.ord c w} :
    0 ≤ y → 0 < d → 0 < e → d + e ≤ s.H →
    s.Rune (Finset.univ.sup o) c w y (d+e) f →
    ∃ X Y, ∃ g : X ⟶ _, ∃ h : Y ⟶ _,
      s.Rune (Finset.univ.sup o) c w y d g ∧ s.Rune (Finset.univ.sup o) c w y e h ∧
      (s.V c).C.triCat.ext X Z Y
  gross {c : Seal.Mode} (hc : c.up) {z} (hz : s.Takes (c := c) z)
      {w y} (hy : 0 ≤ y) {X} {f : X ⟶ s.ord c w} :
    s.Rune (Finset.univ.sup o) c w y s.H f →
    z X = z (s.ord c w) + ∑ i, s.bonus c w (o i) y z

namespace Quest
variable {s} {o : ι → Ribbon P.out S} (q : s.Quest o)
  {c : Seal.Mode} {w : s.seed} {y : ℚ} {d : ℝ}
  {X} {f : X ⟶ s.ord c w}
include q

lemma seed_exists (x : s.G → ℚ) :
    ∃ w : s.seed, w.1.val.width = s.G.extend x ∧ Oriel.Ordinary w :=
  let ⟨_,_,h⟩ := q.lit; ordinary_seed h x

lemma record_exists (hc : c.up) (w) (hy : 0 ≤ y) (hd : d ∈ Set.Ioc 0 s.H) :
    ∃ X, ∃ f : X ⟶ _, s.Rune (Finset.univ.sup o) c w y d f := by
  obtain ⟨_,_,r⟩ := q.record_full hc w hy
  rcases hd.2.eq_or_lt with rfl | lt
  · exact ⟨_,_,r⟩
  have eq : d + (s.H - d) = s.H := add_sub_cancel ..
  rw [← eq] at r
  obtain ⟨_,_,_,_,t,-⟩ := q.cut hy hd.1 (sub_pos.mpr lt) eq.le r
  exact ⟨_,_,t⟩

lemma once (hc : c.up) (hy : 0 ≤ y) (hd : d ∈ Set.Ioc 0 s.H) :
    s.Rune (Finset.univ.sup o) c w y d f ↔
      Stern.Once s.U s.G s.m c w (s.slit (Finset.univ.sup o) y (s.H - d)) f :=
  let ⟨_,_,r⟩ := q.record_exists hc w hy hd; (q.active c w).once r

lemma same {b Y} {g : Y ⟶ s.ord c w}
    (hf : s.Rune b c w y d f) (hg : s.Rune b c w y d g) :
    Oriel.Same f g :=
  (q.active c w).same hf hg (.refl _)

lemma leads (hy : 0 ≤ y) (hd : d ∈ Set.Ioc 0 s.H)
    (hf : s.Rune (Finset.univ.sup o) c w y d f)
    {b Y} {g : Y ⟶ s.ord c w} (hg : s.Rune b c w 0 d g) :
    Leads f g := by
  have t := depth_mem hd
  exact (q.active c w).leads hf hg ((q.toPin.joint_slit hy t _).1.trans
    (Blo.fst.trans (q.toPin.zero_image b t).2))

lemma zero_exists (hc : c.up) (w) (hd : d ∈ Set.Ioc 0 s.H) (b) :
    ∃ X, ∃ f : X ⟶ _, s.Rune b c w 0 d f :=
  q.record_exists hc w le_rfl hd

lemma add {e Y Z} {g : Y ⟶ s.ord c w} {h : Z ⟶ s.ord c w}
    (hy : 0 ≤ y) (hd : 0 < d) (he : 0 < e) (sum : d + e ≤ s.H)
    (hf : s.Rune (Finset.univ.sup o) c w y d f)
    (hg : s.Rune (Finset.univ.sup o) c w y e g)
    (hh : s.Rune (Finset.univ.sup o) c w y (d+e) h) :
    (s.V c).C.triCat.ext X Z Y := by
  obtain ⟨_,_,_,_,r,t,u⟩ := q.cut hy hd he sum hh
  obtain ⟨i,-⟩ := q.same r hf
  obtain ⟨j,-⟩ := q.same t hg
  exact u.of_iso i (.refl _) j

lemma zero_same {b} (hf : s.Rune b c w 0 s.H f) : Oriel.Same f (𝟙 _) :=
  let a := q.active c w
  a.same ((s.rune_full ..).mp hf) a.id (q.toPin.zero_badge b)

variable {z : (s.V c).C.Obj → ℂ}

lemma base_price (hz : s.Takes z) {b} (hf : s.Rune b c w 0 s.H f) :
    z X = z (s.ord c w) :=
  let ⟨i,_⟩ := q.zero_same hf; hz.iso i

lemma price (hc : c.up) (hz : s.Takes z)
    (hy : 0 ≤ y) (hf : s.Rune (Finset.univ.sup o) c w y s.H f)
    {b Y} {g : Y ⟶ s.ord c w} (hg : s.Rune b c w 0 s.H g) :
    z X - z Y = ∑ i, s.bonus c w (o i) y z := by
  rw [q.gross hc hz hy hf, q.base_price hz hg, add_sub_cancel_left]

/-- Allows changing seed representative for the ordinary record. -/
lemma price' (hc : c.up) (hz : s.Takes z) {v : s.seed}
    (hw : Oriel.Ordinary w) (hv : Oriel.Ordinary v) (eq : w.1.val.width = v.1.val.width)
    (hy : 0 ≤ y) (hf : s.Rune (Finset.univ.sup o) c w y s.H f)
    {b Y} {g : Y ⟶ s.ord c v} (hg : s.Rune b c v 0 s.H g) :
    z X - z Y = ∑ i, s.bonus c w (o i) y z := by
  obtain ⟨i⟩ := q.ord_same c hw hv eq
  rw [q.gross hc hz hy hf, q.base_price hz hg, hz.iso i, add_sub_cancel_left]

end Quest
end Foyer

structure Republic (W : Palace S) (D : Daylight S) (r : Reservoir) : Prop where
  quest {P : Pulp W} {I ι : Type} [Fintype ι] {s : Foyer P I}
      {K j} {g : Rise P.l Unit} {bare : Pantry g} {M : ι → Pantry g} {v o} :
    s.Brace D r K j bare M v o → s.Quest o

end OAI.NumberTheory.Langlands.LatticeModifications.Union
