module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Mic
public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Tube
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Zoom

/-!
# Tubes to powered tangent voices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open Filter Set
open scoped Topology

set_option autoImplicit false

open Lucent Crystal Crystal.Singer
open scoped Ac

universe u
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, TauDepth (C i)]
  [Serre.Available.{u}] {ι S : Type} [Fintype ι]

/-!
## Session at a packed chart

Test setting to compare a tangent Mic to source Voice.
-/

section
/-- Nozzles with a sound- and spectrum-compatible front map. -/
structure Amp (a : Sound U) (f : ∀ i, C i) (ι : Type) [Fintype ι] where
  obj : ∀ i, C i
  sound : Sound U
  pulse (i) : Sb (f i) → Sb (obj i)
  rate : I → ℝ
  works (i) : Nozzle (rate i) (pulse i)
  pos (i) : 0 < rate i
  unit (i) : sound.unit i = a.unit i * rate i
  play : Sb (a.base f) → Sb (sound.base obj)
  sub (x) : play (a.sub x) = sound.sub (fun i => pulse i (x i))
  mono : Monotone play
  sup (x y) : play (x ⊔ y) = play x ⊔ play y
  bot : play ⊥ = ⊥
  inf (x y) : play (x ⊓ y) = play x ⊓ play y
  display : Spectrum (a.shutter f) ι → Spectrum (sound.shutter obj) ι
  plane (s u h) : (display s).plane u h = play (s.plane u h)
  mask (s p) : (display s).mask p = play (s.mask p)
  μ (s) : (display s).μ = s.μ

variable {J T : Type} {V : UFrame J} {W : UFrame T} {P : Depot J}
  (A : Annual U V P C) (Z : Zoom W)
  {F : Type} [SemilatticeInf F] [Zero F]

variable (ι F) in
structure Setting where
  K : Set (ι → ℝ)
  sub : K ⊆ wing K
  factor : F → ℝ
  nonneg (s) : 0 ≤ factor s
  base : factor 0 = 1
  D : Chart ι F A.packed
  c : ℝ
  pos : 0 < c
  clear : ClearChart K factor D c
  pages : A.Shelf ι F
  binds : A.Binds (wing K) pages D
  y : T → ι → ℝ
  b : T → ℝ
  z : ι → ℝ
  B : ℝ
  slit : Z.Slit D factor c z B y b
  wide : Z.Wide K y b
  a : Amp (Z.meter A.meter) (fun p => A.boxes p.2) ι

/-- Fee packet and score parameters (before fixing stencil). -/
structure Call (ι S F : Type) [Zero F] where
  e : (S → ℝ) → F
  zero : e 0 = 0
  pool : Set (ι → ℝ)
  amount : ℝ

variable {A Z}

namespace Setting
variable (G : Setting ι A Z F) (Q : Call ι S F)

def mic : Mic (W.prod (V.prod U)) (fun p => C p.2.2) ι S where
  obj := G.a.obj
  sound := G.a.sound
  spec s := G.a.display (G.slit.spec (Q.e s))
  pool := Q.pool
  amount := Q.amount

lemma spec_zero : (G.mic Q).spec 0 = G.a.display (G.slit.spec 0) :=
  congrArg (fun s => G.a.display (G.slit.spec s)) Q.zero

abbrev Face (A : Annual U V P C) (j) := Sb ((A.stripe j).base (A.bus j))

def page (j) (r : P.racks j) : Chart ι F (Face A j) := fun s z h => (G.pages j r s z h).val

def source (D : Stencil ι) (d : T → Slack F) (p : T × J) (r : P.racks p.2) :
    Voice U C S where
  obj := A.bus p.2
  sound := A.stripe p.2
  cues := D.cues (G.page p.2 r) Q.e (d p.1) (G.y p.1) (G.b p.1) (Z.ε p.1)
  unit i := A.meter.unit (p.2, i)
  amount := Q.amount

open MeasureTheory

lemma measure_real (s : S → ℝ) (hm : MeasurableSet Q.pool)
    (hs : Q.pool ⊆ simplex G.z G.B) :
    ((G.mic Q).spec s).μ.real Q.pool =
    G.factor (Q.e s) * (G.c * volume.real Q.pool) := by
  change (G.a.display _).μ.real _ = _
  rw [Amp.μ, G.slit.uniform, Measure.real, Measure.smul_apply, Measure.restrict_apply hm,
    inter_eq_left.mpr hs, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (mul_nonneg (G.nonneg _) G.pos.le), mul_assoc]
  rfl

lemma mass (hm : MeasurableSet Q.pool) (hs : Q.pool ⊆ simplex G.z G.B) :
    (G.mic Q).mass = G.c * volume.real Q.pool := by
  simpa [Q.zero, G.base] using! G.measure_real Q 0 hm hs

lemma ready (hm : MeasurableSet Q.pool) (hs : Q.pool ⊆ simplex G.z G.B)
    (hv : 0 < volume.real Q.pool) (ha : 0 < Q.amount) :
    (G.mic Q).Ready :=
  ⟨hm, (G.mass Q hm hs).symm ▸ mul_pos G.pos hv, ha⟩

lemma strict {s t : F} (h : s ≤ t) :
    (G.slit.spec s).plane 0 0 ⊓ (G.slit.spec t).plane 0 1 =
      (G.slit.spec t).plane 0 0 := by
  simp only [← G.slit.test, Zoom.test, Zoom.see]
  erw [← Sound.Mix.blend_inf]
  apply Sound.Mix.blend_congr
  filter_upwards [G.wide.feasible 0 0] with i hi
  exact congrArg Snapshot.val (G.clear.inter (G.sub hi.1) h (by simpa using (Z.pos i).le))

lemma pure [Fintype S] (he : Tuned G.factor Q.e) (hs : Q.pool ⊆ simplex G.z G.B)
    (hr : (G.mic Q).Ready) : (G.mic Q).Pure where
  toReady := hr
  anti h r hm := by
    change (G.a.display _).mask _ ≤ (G.a.display _).mask _
    rw [Amp.mask, Amp.mask]
    exact G.a.mono (G.slit.mask_antitone (he.mono h) hm)
  strict h := by
    change (G.a.display _).plane _ _ ⊓ (G.a.display _).plane _ _ = (G.a.display _).plane _ _
    rw [Amp.plane, Amp.plane, Amp.plane, ← Amp.inf, G.strict (he.mono h)]
  rate t := by
    change ((G.mic Q).spec t).μ.real Q.pool = _
    rw [G.measure_real Q _ hr.measurable hs, G.mass Q hr.measurable hs, he.rate]

end Setting

end

/-!
## Session tube

Pack source voices at each Session. Cue comparison uses strict intersection
at the **packed chart**, so the ear slack in station cues need not be
resolved locally.
-/

section
variable {J T : Type} {V : UFrame J} {W : UFrame T} {P : Depot J}
  {A : Annual U V P C} {Z : Zoom W}
  {F : Type} [SemilatticeInf F] [Zero F]

abbrev layout (W : UFrame T) (V : UFrame J) (U : UFrame I) :=
  (Fuses.prod V U).add (Fuses.prod W _)

namespace Setting

section Pack
variable (A)

def compress (j) (x : P.racks j → Face A j) : Sb ((A.stripe j).base (A.box j)) :=
  Finset.univ.sup fun r => ((A.stripe j).map (fun _ => Diagonal.incl _ r)).push (x r)

abbrev Input := ∀ j, P.racks j → Face A j

def pack (x : Input A) : Sb A.base :=
  A.mix.blend (X := A.box) (fun j => compress A j (x j))

section
omit [∀ i, TauDepth (C i)]
lemma pack_mono {x y : Input A} (h : ∀ᶠ j in V.f, ∀ r, x j r ≤ y j r) :
    pack A x ≤ pack A y :=
  A.mix.blend_mono (h.mono fun _ hj => Finset.sup_mono_fun fun r _ => Mor.push_mono _ (hj r))

lemma pack_sup (x y : Input A) : pack A (fun j r => x j r ⊔ y j r) = pack A x ⊔ pack A y := by
  unfold pack
  erw [← Sound.Mix.blend_sup]
  refine A.mix.blend_congr (.of_forall fun j => ?_)
  simp only [compress, Mor.push_sup, ← Finset.sup_sup]
  rfl

lemma pack_bot : pack A (fun _ _ => ⊥) = ⊥ := by
  simp only [pack, compress, Mor.push_bot, Finset.sup_bot]
  exact A.mix.blend_bot

lemma pack_raw (x : ∀ j, P.racks j → ∀ i, Sb (A.bus j i)) :
    pack A (fun j r => (A.stripe j).sub (x j r)) =
      A.meter.sub (X := A.boxes) (fun p =>
        Finset.univ.sup fun r => (Diagonal.incl _ r).push (x p.1 r p.2)) := by
  refine A.mix.blend_raw _ (fun j i => Finset.univ.sup fun r =>
    (Diagonal.incl _ r).push (x j r i)) (.of_forall fun j => ?_)
  rw [sub_fsup]
  exact Finset.sup_congr rfl fun r _ => (A.stripe j).sub_push _ _

end

lemma pack_file {x y} (h : A.Files x y) :
    pack A (fun j r => (x j r).val) = y.val := by
  choose f hf using fun j r => (A.stripe j).sub_surjective (x j r).val
  simp only [← hf, pack_raw]
  refine Eq.trans (A.meter.sub_congr ?_) (h f (.of_forall hf))
  refine .of_forall fun p => eq_of_forall_ge_iff fun _ => ?_
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Mor.push_le_iff,
    Sb.prodPi_le_iff]
  rfl

end Pack

variable (G : Setting ι A Z F)

lemma pack_page {z} (hz : z ∈ wing G.K) (s h) :
    pack A (fun j r => G.page j r s z h) = (G.D s z h).val :=
  pack_file A (G.binds _ hz s h)

/-- The slack allowed in a station call is absorbed at the packed chart. -/
lemma pack_relax {z} (hz : z ∈ wing G.K) (s h) (d : Slack F) :
    pack A (fun j r => d.relax (G.page j r) s z h) ≤ (G.D s z h).val := by
  have key : G.D d.tint z h ⊓ G.D s z d.high ≤ G.D s z h :=
    calc
      _ ≤ G.D (d.tint ⊓ s) z h ⊓ G.D s z (max h d.high) :=
        inf_le_inf (G.clear.anti hz inf_le_left h)
          ((G.clear.outline s).mono hz (le_max_right ..))
      _ = _ := G.clear.inter hz inf_le_right (le_max_left ..)
  refine le_trans (b := (G.D d.tint z h).val ⊓ (G.D s z d.high).val) ?_ key
  rw [← G.pack_page hz, ← G.pack_page hz]
  exact le_inf (pack_mono _ (.of_forall fun _ _ => inf_le_left))
    (pack_mono _ (.of_forall fun _ _ => inf_le_right))

abbrev Board (A : Annual U V P C) (T : Type) := ∀ p : T × J, P.racks p.2 → Face A p.2

def front (x : Board A T) :=
  G.a.play ((Z.mix A.meter).blend (X := fun _ => A.boxes) (fun t => pack A (fun j => x (t, j))))

lemma front_mono {x y : Board A T} (h : ∀ᶠ p in (W.prod V).f, ∀ r, x p r ≤ y p r) :
    G.front x ≤ G.front y := by
  change ∀ᶠ t in W.f, ∀ᶠ j in V.f, ∀ r, x (t,j) r ≤ y (t,j) r at h
  exact G.a.mono ((Z.mix _).blend_mono (h.mono fun _ => pack_mono A))

lemma front_sup (x y : Board A T) :
    G.front (fun p r => x p r ⊔ y p r) = G.front x ⊔ G.front y := by
  unfold front
  erw [← Amp.sup, ← Sound.Mix.blend_sup]
  exact congrArg _ ((Z.mix _).blend_congr (.of_forall fun _ => pack_sup ..))

lemma front_bot : G.front (fun _ _ => ⊥) = ⊥ := by
  unfold front
  simp only [pack_bot, Sound.Mix.blend_bot]
  exact G.a.bot

lemma front_fsup {α : Type} (s : Finset α) (x : α → Board A T) :
    G.front (fun p r => s.sup fun k => x k p r) = s.sup fun k => G.front (x k) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sup_empty]; exact G.front_bot
  | insert k s _ ih =>
    simp only [Finset.sup_insert, ← ih]
    exact G.front_sup ..

lemma front_seek (s h) :
    G.front (fun p r => G.page p.2 r s (G.y p.1) (G.b p.1 + Z.ε p.1 * h)) =
      (G.a.display (G.slit.spec s)).plane 0 h := by
  simp only [Amp.plane, ← G.slit.test, Zoom.test, Zoom.see, front]
  have hx := G.wide.feasible 0 h
  simp only [smul_zero, add_zero] at hx ⊢
  exact congrArg _ ((Z.mix _).blend_congr (hx.mono fun _ hm => G.pack_page (G.sub hm.1) ..))

lemma front_relax (d : T → Slack F) (s u h) :
    G.front (fun p r => (d p.1).relax (G.page p.2 r) s (G.y p.1 + Z.ε p.1 • u)
      (G.b p.1 + Z.ε p.1 * h)) ≤ (G.a.display (G.slit.spec s)).plane u h := by
  simp only [Amp.plane, ← G.slit.test, Zoom.test, Zoom.see, front]
  exact G.a.mono ((Z.mix _).blend_mono ((G.wide.feasible u h).mono fun _ hm =>
    G.pack_relax (G.sub hm.1) ..))

def send (k : T × J × I) (r : P.racks k.2.1) (x : Sb (A.bus k.2.1 k.2.2)) :=
  G.a.pulse k ((Diagonal.incl _ r).push x)

lemma front_raw (x : ∀ p : T × J, P.racks p.2 → ∀ i, Sb (A.bus p.2 i)) :
    G.front (fun p r => (A.stripe p.2).sub (x p r)) =
      G.a.sound.sub (X := G.a.obj) (fun k => Finset.univ.sup fun r =>
        G.send k r (x (k.1,k.2.1) r k.2.2)) := by
  unfold front
  have hk := fun t => pack_raw A (fun j => x (t,j))
  simp only [hk]
  erw [Sound.Mix.blend_sub, G.a.sub]
  apply Sound.sub_congr
  exact .of_forall fun k => (G.a.works k).fsup _ _

variable (Q : Call ι S F) (D : Stencil ι) (d : T → Slack F)

def tube : Tube (layout W V U) (G.source Q D d) ((G.mic Q).voice D) where
  rate := G.a.rate
  send := G.send
  rate_pos := .of_forall G.a.pos
  money := .of_forall fun k _ => by
    change G.a.sound.unit k * Q.amount = G.a.rate k * (A.meter.unit k.2 * Q.amount)
    rw [G.a.unit, mul_comm _ (G.a.rate _), mul_assoc]
    rfl
  works := .of_forall fun k _ => (G.a.works k).pre (G.a.pos k).le _
  front := G.front
  mono := G.front_mono
  sup := G.front_sup
  raw := G.front_raw
  high s := by
    have h := G.front_relax d (Q.e s) 0 1
    simp only [smul_zero, add_zero, mul_one] at h
    exact h
  seek s a := (G.front_seek (Q.e s) (a + D.step)).ge
  given s a :=
    (G.front_fsup D.neighbors
      (fun q p r => (d p.1).relax (G.page p.2 r) (Q.e s)
        (G.y p.1 + Z.ε p.1 • q.1) (G.b p.1 + Z.ε p.1 * (a+q.2)))).le.trans
      (Finset.sup_mono_fun fun _ _ => G.front_relax ..)
  base := by
    change G.front _ = (G.a.display (G.slit.spec (Q.e 0))).plane 0 0
    rw [Q.zero, ← G.front_seek]
    simp only [mul_zero, add_zero]
    rfl

end Setting

omit [Serre.Available.{u}] [Fintype ι]
lemma air_clear {K : Set (ι → ℝ)} {y b} (h : Z.Wide K y b) (a : Air ι) :
    ∀ᶠ t in W.f, a.Clear K (y t) (b t) (Z.ε t) := by
  have h₀ := h.feasible 0 0
  simp only [smul_zero, add_zero, mul_zero] at h₀
  have hf : ∀ᶠ t in W.f, ∀ r ∈ a.shifts,
      y t + Z.ε t • r.1 ∈ K ∧ 0 < b t + Z.ε t * r.2 :=
    (eventually_all_finset _).mpr fun _ _ => h.feasible ..
  filter_upwards [h₀, hf, h.slim.eventually (gt_mem_nhds a.pos)] with t h0 ht ha
  exact ⟨h0.1, h0.2, Z.pos _, ha, ht⟩

lemma Air.Clear.mono {K K' : Set (ι → ℝ)} {y b w} {a : Air ι} (h : a.Clear K y b w)
    (hs : K ⊆ K') : a.Clear K' y b w :=
  ⟨hs h.y_mem, h.b_pos, h.w_pos, h.small, fun r hr => ⟨hs (h.clear r hr).1, (h.clear r hr).2⟩⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
