module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Radio
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Tender
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Diary

/-!
# Career

An era of stages. Its Sticker invoice, warranted at an appointment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology Supply PIT Anchor Almanac Emission Cuisine.Tide
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I J : Type} {W : I → WireSys B.N} {U : UFrame I}

structure SetYear (_s : g.Shop) (X : WireSys B.N) where
  x : Tailor X
  v : x.a.View

abbrev Studio (s : g.Shop) (W : I → WireSys B.N) :=
  ∀ i, SetYear s (W i)

abbrev Studio.costumes (a : Studio s W) :
    Costume.Yearly g.costumer (B.theme S W) :=
  fun i => (a i).x.actor s

abbrev Studio.years (a : Studio s W) : Years B.N.op (B.theme S W) :=
  a.costumes.years fun i => (a i).v

structure Career (s : g.Shop) (_U : UFrame I) (W : I → WireSys B.N) where
  studio : Studio s W
  m : (B.theme S W).Records
  f : Face

namespace Career
variable (K : Career s U W)

abbrev years := K.studio.years
@[instance_reducible] def lot : Lot B.N.op I where
  M := K.years.machine K.m
  v := K.years.viewer K.m
  wires i := (K.years i).wires
  hedge := {
    st := K.m.station U K.f
    roles := K.years.scenery.rolesSeed
    region := K.years.scenery.regionSeed
    guard := .any _
  }
abbrev st := K.lot.hedge.st
abbrev tray := fun i => (K.m i).tray

abbrev word (t : Sticker I) := t.word K.tray

abbrev note (x y : ℕ) (t : Sticker I) := t.shipment x y K.tray

abbrev Issue (t : Sticker I) := Remote S W (K.word t)

def stipend (t : Sticker I) (i : I) :=
  K.st.unit t.mark i / (B.fuel S).ribbon (K.word t i)

abbrev radio (t : Buoy I B.N.op) : Radio s W :=
  fun i => ⟨(K.studio i).x, (K.studio i).v, K.m i, t.bag i, t.aux i⟩

structure Runs : Prop where
  ci : U.CI
  ready : g.Ready
  sound : ∀ᶠ i in U.f, (K.m i).Sound
  keyed : ∀ᶠ i in U.f, (K.studio i).x.Key s
  pos (t : Sticker I) : t.Focal K.st → ∀ᶠ i in U.f,
    0 < K.st.unit t.mark i ∧ 0 < (B.fuel S).ribbon (K.word t i)
  fee (t : Buoy I B.N.op) : t.Valid K.lot → ∃ m,
    Tendsto (fun i => g.rank (t.aux i) * K.st.unit t.mark i) U.f (𝓝 m)

abbrev Draft [Serre.Available.{0}] := Inlay K.lot (Plaque S)

end Career

variable [GenericKit.{0}] [VelocityKit.{0}]

structure Meeting (S : FieldSetup F) (W : I → WireSys B.N) where
  o : Outpost B
  l : S.Scope o.p
  a : S.QuakeShape
  run : Mission.Run W o l (fun _ => a)
  b : Banner l a


namespace Career
variable (K : Career s U W) (M N : Meeting S W)

abbrev diary (t : Sticker I) : Diary M.o M.b W (K.note M.b.x M.b.z t) :=
  ⟨M.run, prospectus ..⟩

abbrev Reads (t : Sticker I) (Ω : Plaque S) (p : K.Issue t) :=
  (K.diary M t).Reads U Ω p

abbrev Covers (wide : Qty → Prop) (t : Sticker I) : Prop :=
  wide t.fare ∧ t.Focal K.st

def Audited (wide : Qty → Prop) (μ : Qty → ℝ) : Prop :=
  ∀ t, K.Covers wide t → ∃ c, (K.diary M t).Good U (K.stipend t) c (μ t.fare)

def Coupled (wide : Qty → Prop) : Prop :=
  ∀ t, K.Covers wide t → ∀ Ω, ∃ p, K.Reads M t Ω p ∧ K.Reads N t Ω p

def Collects (wide : Qty → Prop) : Prop :=
  ∀ t, K.Covers wide t → ∀ Ω, ∃ p, K.Reads M t Ω p

open Classical in
def issue (t : Sticker I) (Ω : Plaque S) : K.Issue t :=
  if h : ∃ p, K.Reads M t Ω p then h.choose else (fun _ => ⊥)

variable [Serre.Available.{0}]

def invoice : K.Draft :=
  ⟨fun t => (K.radio t).ink U (K.issue M t.toSticker)⟩


def Voices (wide : Qty → Prop) (k : K.Draft) : Prop :=
  ∀ (t : Buoy I B.N.op), wide t.fare → t.Valid K.lot →
    ∀ p, (∀ Ω, K.Reads M t.toSticker Ω (p Ω)) →
      (K.radio t).Says U p (k.k t)

structure Broker (wide : Qty → Prop) (μ : Qty → ℝ) : Prop where
  runs : K.Runs
  audited : K.Audited M wide μ
  collects : K.Collects M wide

structure Resonates (wide : Qty → Prop) (μ : Qty → ℝ) (k : K.Draft) : Prop
    extends K.Broker M wide μ where
  voices : K.Voices M wide k


variable {K M N} {wide thin : Qty → Prop} {μ ν : Qty → ℝ} {k : K.Draft}

omit [Serre.Available] in
lemma Broker.mono (h : K.Broker M wide μ) (e : ∀ x, thin x → wide x) :
    K.Broker M thin μ :=
  ⟨h.runs,fun t c => h.audited t ⟨e _ c.1,c.2⟩,
    fun t c => h.collects t ⟨e _ c.1,c.2⟩⟩

lemma Resonates.mono (h : K.Resonates M wide μ k) (e : ∀ x, thin x → wide x) :
    K.Resonates M thin μ k :=
  ⟨h.toBroker.mono e, fun t d => h.voices t (e _ d)⟩

omit [Serre.Available] in
lemma Coupled.mono (h : K.Coupled M N wide) (e : ∀ x, thin x → wide x) :
    K.Coupled M N thin :=
  fun t c => h t ⟨e _ c.1,c.2⟩

omit [Serre.Available] in
lemma Coupled.symm (h : K.Coupled M N wide) : K.Coupled N M wide := by
  intro t c Ω
  obtain ⟨p,hp⟩ := h t c Ω
  exact ⟨p,hp.symm⟩

omit [Serre.Available] in
lemma Coupled.collects (h : K.Coupled M N wide) : K.Collects M wide := by
  intro t c Ω
  obtain ⟨p,hp,-⟩ := h t c Ω
  exact ⟨_,hp⟩


omit [Serre.Available] in
lemma Broker.reads (h : K.Broker M wide μ) {t} (c : K.Covers wide t)
    (Ω) : K.Reads M t Ω (K.issue M t Ω) := by
  rw [issue, dite_eq_left (h.collects _ c Ω)]
  exact (h.collects _ c Ω).choose_spec

omit [Serre.Available] in
lemma Coupled.reads_iff (h : K.Coupled M N wide)
    (l : K.Audited M wide μ) (r : K.Audited N wide ν)
    {t} (c : K.Covers wide t) (Ω) (p) :
    K.Reads M t Ω p ↔ K.Reads N t Ω p := by
  obtain ⟨q,e,e'⟩ := h _ c Ω
  obtain ⟨_,l⟩ := l _ c
  obtain ⟨_,r⟩ := r _ c
  exact (l.reads_iff_dist e p).trans (r.reads_iff_dist e' p).symm

lemma Resonates.transfer (h : K.Resonates M wide μ k)
    (u : K.Coupled M N wide) (b : K.Audited N wide ν) :
    K.Resonates N wide ν k where
  runs := h.runs
  audited := b
  collects := u.symm.collects
  voices t d v p r := h.voices t d v p fun Ω =>
    (u.reads_iff h.audited b ⟨d,v.focal⟩ _ _).mpr (r Ω)


lemma Resonates.invoice_eq (h : K.Resonates M wide μ k)
    (t : Buoy I B.N.op) (d : wide t.fare) (v : t.Valid K.lot) :
    (K.invoice M).k t = k.k t :=
  (h.voices t d v _ (h.reads ⟨d,v.focal⟩)).eq _ _

lemma Resonates.congr (h : K.Resonates M wide μ k)
    {j : K.Draft} (e : ∀ (t : Buoy I B.N.op), wide t.fare →
      t.Valid K.lot → j.k t = k.k t) :
    K.Resonates M wide μ j :=
  ⟨h.toBroker, fun t d v p q => (e t d v).symm ▸ h.voices t d v p q⟩

lemma Resonates.invoice_self (h : K.Resonates M wide μ k) :
    K.Resonates M wide μ (K.invoice M) := h.congr h.invoice_eq


omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma Runs.metered (h : K.Runs) (t : Buoy I B.N.op) (v : t.Valid K.lot) :
    ∃ c, (K.radio t).Metered U (K.stipend t.toSticker) c := by
  obtain ⟨c,e⟩ := h.fee t v
  refine ⟨c,v.holds,
    h.keyed.mono fun _ hi => ⟨h.ready,hi.shiny.toStaffed⟩,
    (h.pos _ v.focal).mono fun _ hi => div_pos hi.1 hi.2, e.congr' ?_⟩
  filter_upwards [h.pos _ v.focal] with i hi
  symm
  rw [stipend, Sight.factor, ← mul_assoc]
  change _ / _ * (B.fuel S).ribbon (K.word t.toSticker i) * _ = _
  rw [div_mul_cancel₀ _ hi.2.ne', mul_comm]

lemma Broker.speak_eq (h : K.Broker M wide μ) (t : Buoy I B.N.op)
    (d : wide t.fare) (v : t.Valid K.lot) (Ω) {p q}
    (hp : K.Reads M t.toSticker Ω p) (hq : K.Reads M t.toSticker Ω q) :
    (K.radio t).speak U p = (K.radio t).speak U q := by
  obtain ⟨_,g⟩ := h.audited t.toSticker ⟨d,v.focal⟩
  obtain ⟨_,m⟩ := h.runs.metered t v
  exact m.eq _ _ ((g.reads_iff_dist hq p).mp hp)


lemma Broker.resonates (h : K.Broker M wide μ)
    (a : ∀ (t : Buoy I B.N.op), wide t.fare → t.Valid K.lot →
      (K.radio t).Says U (K.issue M t.toSticker) (k.k t)) :
    K.Resonates M wide μ k where
  toBroker := h
  voices t d v p r Ω := by
    rw [show (fun b => (K.radio t).speak U (p b)) =
      fun b => (K.radio t).speak U (K.issue M t.toSticker b) from
      funext fun b => h.speak_eq t d v b (r b) (h.reads ⟨d,v.focal⟩ _)]
    exact a t d v Ω

end Career


end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
