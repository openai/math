module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Backdrop
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Pigment
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canopy

/-!
# Book levels and prepared sheets

Level: the backdrop captures sufficiently many digits through
an affordable-discriminant label. Combines calibration/Mirror
with the Canopy sheet budget.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Angular Tiles FundamentalCurve LieQuotient Real _root_.Filter

variable {B : Base} {Ω : Tower B}
  {S : Song Ω.K} {q : LieQuotient Ω.K} {h : Nat.Primes → Ω.K}
  {c : Backdrop Ω}

open scoped Meridian
variable [B.Valid] [Ω.Valid] [HaveScene]
variable {C : Score S} {m : ℕ} {T : ℝ}

lemma grounded (hf : q ≤ c.q) (P : ℝ) :
    Grounded q (mirror c) P (Leaf.zones hf P) := by
  refine ⟨fun _ ht x y hx hy => (close_iff hf ..).mpr (ht _ hx _ hy), ?_, ?_⟩
  · obtain ⟨x, hx⟩ := PlacePt.place_surjective Ω.K (.id ℚ) (.infinite default)
    exact ⟨x, _, hx⟩
  · rintro _ ⟨x, ⟨v, hx⟩, rfl⟩
    exact ⟨x, v, hx, fun _ _ hz => hz⟩

lemma Center.pulse (cen : Center S q h c) (hd : Drums h) : Pulse c.sky.good h := by
  change Pulse c.good h
  rw [cen.primes]
  exact fun p hp _ ht hc => hd.pulse q p hp _ ht hc

lemma Center.based (cen : Center S q h c)
    {r : Ribbon c.sky} (hm : (mirror c).Masked S r.D) :
    Leaf.Based cen.fine r := by
  intro k hk
  obtain ⟨x, rfl⟩ := c.q.proj_surjective k
  rw [projOfLE_proj, proj_eq_one] at hk
  exact (hm x).mpr (cen.heard.mask hk)

variable [PeriodRings]

structure Level (q : LieQuotient Ω.K) (h : Nat.Primes → Ω.K)
    (C : Score S) (U : S.M.Book C.d) (T : ℝ) (c : Backdrop Ω) (E : GField) : Prop
    extends Center S q h c where
  border : S.border ≤ E
  label : artin Ω.K E ≤ c.q
  cost : PNT.logRD E ≤ precision T ^ 2
  reads {σ τ} : E.proj σ = E.proj τ →
    U.rep.red (digits T) σ = U.rep.red (digits T) τ

def HasLevels (S : Song Ω.K) (q : LieQuotient Ω.K)
    (h : Nat.Primes → Ω.K) : Prop :=
  ∀ (C : Score S) (U : S.M.Book C.d), ∀ᶠ T in atTop,
    ∃ c E, Level q h C U T c E

namespace Level

variable {U : S.M.Book C.d} {E : GField}
variable (L : Level q h C U T c E)

abbrev tag : c.sky.G →ₜ* E.G := toArtin L.label

lemma proj (x : Ω.K) :
    E.proj (GalCompact.gal Ω.K x) = L.tag ((mirror c).proj x) :=
  (toArtin_proj L.label x).symm

variable {r : Ribbon c.sky}

structure Fine (P : Sheet Ω.K r) (m : ℕ) : Prop where
  sharp : P.Sharp (mirror c) C q T
  resolved (s : Side) (b : Band) (hb : b.Good) :
    Leaf.Resolved L.fine (precision T) L.label (P.pix s b) (P.rep s b)
  budget (s : Side) (b : Band) (hb : b.Good) :
    (∀ i, ((P.pix s b).shape i).Regular) ∧
    ∑ i, ((P.pix s b).shape i).energy ≤ b.cost s m (precision T)

lemma sheet (hc : Leaf.Canopy q m) (hp : 1 ≤ precision T)
    (hm : (mirror c).Masked S r.D)
    {g} (hg : g ∈ C.D) (he : (mirror c).proj g = r.g) :
    ∃ P : Sheet Ω.K r, L.Fine P m := by
  choose pix rep spec using hc.pixel (L.toCenter.based hm) hp L.label L.cost
  refine ⟨⟨g, pix, rep⟩, ?_, fun s b hb => (spec s b hb).1, fun s b hb => (spec s b hb).2⟩
  refine ⟨⟨hg, fun x => (hm.carrier rfl he x).mp⟩,
    fun s b hb => (spec s b hb).1.supported,
    fun s b hb i => (r.thick_ne_zero hb s).mp ((spec s b hb).1.mem i),
    fun s b hb i z hz => ?_⟩
  apply (close_iff L.fine ..).mpr
  unfold Sheet.atPane
  rw [Mirror.down_up]
  exact (spec s b hb).1.close i hz

variable {L} {P : Sheet Ω.K r}

lemma Fine.location (hf : L.Fine P m)
    {s} {b : Band} (hb : b.Good) (i : P.pane s b) (z : c.sky.Z)
    (hz : ((P.pix s b).shape i).thick z ≠ 0) :
    E.proj (GalCompact.gal Ω.K (P.atPane (mirror c) s b i).2) =
      L.tag z.2 := by
  rw [L.proj]
  change L.tag ((mirror c).proj ((mirror c).label _)) = _
  rw [Mirror.proj_label]
  exact ((hf.resolved s b hb).label i (subset_closure hz)).symm

lemma Fine.legible (hf : L.Fine P m) : P.Legible (mirror c) C U T := by
  intro s b hb i z hz
  apply L.reads
  rw [hf.location hb i _ hz, L.proj]
  rfl

lemma Fine.matching (hf : L.Fine P m) (hS : S.Valid) (hd : Drums h)
    (hm : Meter C m T) (hD : C.Damped q (precision T)) (p : (C.tempo m T).Plan) :
    (P.paint (mirror c) hm p).Matches :=
  hf.sharp.matching hm p U hD hS L.toCenter.reflects (L.toCenter.pulse hd) hf.legible

end Level
end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
