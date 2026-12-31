module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Boot.Fuel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Budget
import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Spot
import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Direct
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MeshMore
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet.Microphone
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.ArithmeticGeometry.Langlands.Word.Card
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Local
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay
import OAI.MeasureTheory.Langlands.Accrues

@[expose] public section

noncomputable section

open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Boot

/-!
# Heating one box

Wind a positive marker at the fixed required scale in this low
ranking, with a common background played exactly. For each level
find an error-tolerant replacement billed within the format rate.
The constant is independent of station or box.
-/

open Rim Pitch Lab EN _root_.MeasureTheory _root_.Filter

/-- Draw on one box. -/
abbrev bake (g : Geo) (b : Pitch.Box) {A} (s : g.Addr → g.S.Flag A) :=
  (g.scene (g.box .low b)).draw s

variable {g : Geo} {b : Pitch.Box} {A : Alphabet}

/-- Play of a static flag is cheap. -/
lemma static_fee (hg : g.F.SlotLaw) (hb : (g.box .low b).Regular)
    (w : g.S.Flag A) (t : ℝ) :
    (g.F.fee _).bill (((g.F.slot (g.box .low b)).play w).ge t) ≤ ↑(g.box .low b).energy := by
  rw [Screen.ge_play, Fee.bill_st, hg.fee_total hb]
  apply EReal.coe_le_coe
  exact mul_le_of_le_one_left (Shape.energy_nonneg _) (g.S.rk_le_one _)

lemma static_stub (hg : g.F.SlotLaw) (hb : (g.box .low b).Regular)
    {ε e} (hε : 0 ≤ ε) (he : (g.box .low b).energy ≤ e * formatCost b)
    (w : g.S.Flag A) (t : ℝ) :
    g.Stub b ((bake g b (fun _ => w)).ge t) ε e := by
  rw [bake, (g.scene_sound hg _).draw_const w]
  refine ⟨_,?_,(static_fee hg hb w t).trans (EReal.coe_le_coe he)⟩
  exact (rdist_self _).trans_le hε

variable {H : GField} {π : g.K.G →ₜ* H.G} {code : g.Addr → H.G}

def Labeled {g : Geo} {H : GField} (π : g.K.G →ₜ* H.G) (code : g.Addr → H.G)
    (b : Pitch.Box) : Prop :=
  ∀ z : g.K.Z, z.1.toAdd ∈ b.band.region → code (g.C.tag z) = π z.2

lemma displays (hg : g.F.SlotLaw) (hc : Labeled π code b) (M : H.G → g.S.Flag A) :
    Displays g.F .low π Set.univ M (bake g b (M ∘ code)) := by
  refine displays_of_partition hg (g.C.partition _) code ?_ ?_
  · intro i
    refine .of_forall (fun z hz => ?_)
    obtain ⟨rfl,hne⟩ := (g.C.mem_cell ..).mp hz
    exact (hc z ((mem_box ..).mp hne)).symm
  · intro i; exact (g.scene_sound hg _).res_draw _ i

lemma law (hg : g.F.SlotLaw) (hc : Labeled π code b) (M : H.G → g.S.Flag A)
    {μ : Measure ℝ} (hl : ∀ β, (M β).law = μ) :
    (bake g b (M ∘ code)).law = μ := by
  rw [(displays hg hc M).law_eq hg (.of_forall fun _ _ => trivial) (fun β _ => hl β),
    (hg.slot_rank _).mpr (box_mass_pos ..), ENNReal.ofReal_one, one_smul]

lemma bake_scale_play (hg : g.F.SlotLaw) (x : g.Addr → g.S.Flag A) (r : ℝ)
    (w : g.S.Flag A) {y} (h : ∀ a, y a = (x a).scale r + w) :
    bake g b y = (bake g b x).scale r + (g.F.slot (g.box .low b)).play w := by
  have s := g.scene_sound hg (g.box .low b)
  rw [bake, funext h, s.draw_add _ (fun _ => w), s.draw_scale, s.draw_const]
  rfl

private lemma flat_box (b : Pitch.Box) (π : g.K.G →ₜ* H.G) :
    Flat (g.box .low b) .low π Set.univ b.band b.age := by
  refine .of_forall fun z => ?_
  change b.profile z = ((b.profile (G := H.G)).pull π) z
  rw [Profile.pull_apply, b.profile_apply, b.profile_apply]
  rfl

private lemma format_spot {κ q d : ℝ} (hk : 0 < κ) (hq : 0 ≤ q) (hd : 0 ≤ d) (b : Pitch.Box) :
    budget b.band b.age κ q d ≤ (d * (1+κ + q/κ)) * formatCost b := by
  have hr : q / κ ≤ q / κ * Real.log (2/b.band.len) :=
    le_mul_of_one_le_right (by positivity) (format_log _)
  unfold budget
  have ha := b.band.lower_pos
  have hl := b.band.len_pos
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) (by positivity)).trans_eq (by
    rw [formatCost, Box.mass]; ring)

/-- Uniform heating certificate for specified law, scale, and costs. -/
def Rate (μ : Measure ℝ) (d e q r t ε C : ℝ) : Prop :=
  ∀ (g : Geo) (b : Pitch.Box), g.F.SlotLaw → (g.box .low b).Regular →
    (g.box .low b).energy ≤ e * formatCost b →
    ∀ {H : GField} (π : g.K.G →ₜ* H.G) (code : g.Addr → H.G), Labeled π code b →
    ∀ {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
      {ρ : ZpMatRep p (AbsGal ℚ) ι} {N : Mic g.S},
      Law g.F N ρ ⊥ π d →
    ∀ (m : ℕ), 0 < m →
    ∀ (D E : ALab finiteKit) (f : H.G → Piece D.lab E.lab),
      (∀ x : D, p^m • x = 0) → (∀ x : E, p^m • x = 0) → 1 < Nat.card E →
      Winding.IsReading ρ m H Set.univ D E f →
      Real.log (Nat.card D) / Real.log (Nat.card E) = q →
      (∀ β, (N.mark (f β)).law = μ) →
    ∀ (w : g.S.Flag D.lab) (s : H.G → g.S.Flag D.lab),
      (∀ β, (s β).law = μ) →
      (∀ β, s β = (N.mark (f β)).scale r + w) →
      g.Stub b ((bake g b (s ∘ code)).ge t) ε C

theorem has_rate (μ : Measure ℝ) [IsFiniteMeasure μ] {d e q r ε : ℝ}
    (hd : 0 < d) (he : 0 < e) (hq : 0 ≤ q) (hr : 0 < r) (t : ℝ) (hε : 0 < ε) :
    ∃ C > 0, Rate μ d e q r t ε C := by
  obtain ⟨κ,hk,T,hT,k,hc,stub⟩ := spot μ μ hr t hε
  let a := d * (1+κ + q/κ) + T*e
  have ha : 0 < a := by unfold a; positivity
  refine ⟨k * (a+e), by positivity, ?_⟩
  intro g b hg hb eng H π code hl p _ ι _ _ ρ N rim m hm D E f hD hE hcard hread
    hlog hmark w s hs eq
  let x := fun β => N.mark (f β)
  let u := bake g b (x ∘ code)
  have dis := displays hg hl x
  have len : b.band.len ≤ 0.54 := b.band.len_le.trans (by norm_num [bandwidth])
  have pay := rim.bound .low hb (coset_univ H) b.band len b.pos (flat_box b π)
    m hm D E f hD hE hcard hread dis hk hT.le
  rw [hlog] at pay
  have prox : Proxy (g.F.fee _) u κ T (a * formatCost b) := by
    refine (proxy hg hb hk.le pay).mono ?_
    unfold a
    rw [add_mul, mul_assoc T]
    exact add_le_add (format_spot hk hq hd.le b) (mul_le_mul_of_nonneg_left eng hT.le)
  have bake_eq : bake g b (s ∘ code) =
      u.scale r + (g.F.slot (g.box .low b)).play w :=
    bake_scale_play hg _ _ _ fun _ => eq _
  have cost := formatCost_pos b
  rw [bake_eq, Pitch.Geo.Stub, mul_assoc, add_mul]
  exact stub _ _ _ _ _ (mul_pos ha cost).le (mul_pos he cost).le
    (law hg hl x hmark) (bake_eq ▸ law hg hl s hs) prox
    (fun _ => (static_fee hg hb w _).trans (EReal.coe_le_coe eng))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Boot

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Boot

/-!
# Heating a constant-timestamp pivot

Decompose via microphone. Gaussian rate normalized even for the
cold pivot. Apply `Rate` with its specified markers.
-/

open Pitch Physics ProbabilityTheory Fwd Fwd.E

def Normal : Prop :=
  ∀ {S : Static} (C : Climate S), C.Valid →
    ∀ {A B : Alphabet} (p : Port A B) (t : ℝ), t^2 * Real.log (Nat.card A) = 1 →
      (C.tag p t).law = gaussianReal 0 1

/-- Static panel at a specified timestamp. -/
def panel {P : Seed} (v : Station P) (o : Ori) (k : Bool) (τ : ℝ) (a : v.g.Addr) :
    v.g.S.Flag (v.hidden.prod v.wire) :=
  pivot v.c (.refl v.hidden) o (if k then P.raw v.m o τ (v.code a) else 0)

/-- Pricing condition at a given error and level. -/
def Glows {P : Seed} (v : Station P) (o : Ori) (k : Bool) (t ε C : ℝ) : Prop :=
  ∀ b : Pitch.Box, (∀ x ∈ b.band.region, Packet.ok v.m x) →
    ∀ τ : ℝ, v.g.Stub b ((bake v.g b (panel v o k τ)).ge t) ε C

private theorem word_nontrivial (P : Seed) (m : ℕ) (hm : 0 < m) :
    Nontrivial (P.W m) := by
  change Nontrivial (Word P.K (m^100))
  rw [← Fintype.one_lt_card_iff_nontrivial, Word.card]
  exact one_lt_pow₀ (resChar P.K).prop.one_lt
    (mul_pos (pow_pos hm _) (absDegree_pos P.K)).ne'

section Static

variable (P : Packet) (m : ℕ) (o : Ori)

private theorem mic_temp :
    Real.sqrt (P.outArity o) * temp (P.outLab m o) = temp (P.W m) := by
  have hp : 0 < (P.outArity o : ℝ) := Nat.cast_pos.mpr (P.outArity_pos o)
  rw [temp, temp, P.card_outLab m o, Nat.cast_pow, Real.log_pow, Real.sqrt_mul hp.le]
  rw [mul_inv, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hp).ne']

variable {S : Static} (C : Climate S) (τ : ℝ)

private theorem mic_scale (h : C.Valid) (β : P.G m) :
    (C.mic.mark (P.mic m o τ β).piece).scale (Real.sqrt (P.outArity o)) =
      C.tag (P.mic m o τ β) (temp (P.W m)) := by
  rw [Climate.mic_mark, h.scale_tag _ _ (Real.sqrt_nonneg _),
    Port.piece_port, one_div]
  exact congrArg _ (mic_temp P m o)

private theorem split (h : C.Valid) :
    ∃ w : S.Flag (P.bank m).lab, ∀ β : P.G m,
      pivot C (.refl _) o (P.raw m o τ β) =
        (C.mic.mark (P.mic m o τ β).piece).scale (Real.sqrt (P.outArity o)) + w := by
  cases o
  · refine ⟨0, fun β => ?_⟩
    rw [mic_scale P m _ C τ h, add_zero]
    exact P.pivot_low m S C τ β
  · refine ⟨C.thermal _ (-temp (P.W m)), fun β => ?_⟩
    rw [mic_scale P m _ C τ h, add_comm]
    exact P.pivot_high m S C h τ β

end Static

theorem glows [PeriodRings] (hn : Normal) {P : Seed} (R : P.Registry)
    {d e} (hd : 0 < d) (he : 0 < e) (o : Ori) (k : Bool) (t : ℝ) {ε} (hε : 0 < ε) :
    ∃ C > 0, ∀ (v : Station P), Fuel R d e v → 0 < v.m → Glows v o k t ε C := by
  cases k
  · refine ⟨e, he, fun v f _ b _ _ => ?_⟩
    exact static_stub f.fit.sound.toSlotLaw (f.energy b).1 hε.le (f.energy b).2
      (pivot v.c (.refl v.hidden) o 0) t
  have ha : 0 < (P.outArity o : ℝ) := Nat.cast_pos.mpr (P.outArity_pos o)
  obtain ⟨C,hc,rate⟩ := has_rate (gaussianReal 0 1) hd he
    (show 0 ≤ ((P.d:ℝ)+1) / P.outArity o by positivity) (Real.sqrt_pos.mpr ha) t hε
  refine ⟨C,hc,fun v f hm b hb τ => ?_⟩
  have hl : Labeled f.π v.code b :=
    fun z hz => (f.label z (hb _ hz)).2
  have hv := f.fit.valid
  have := word_nontrivial P v.m hm
  obtain ⟨w, hw⟩ := split P.toPacket v.m o v.c τ hv
  refine rate v.g b f.fit.sound.toSlotLaw (f.energy b).1 (f.energy b).2
    _ _ hl f.rim v.k (pow_pos hm _)
    (P.bank v.m) (P.outLab v.m o) (fun β => (P.mic v.m o τ β).piece)
    (R.bank_killed v.m) (R.outLab_killed v.m o) Finite.one_lt_card
    (R.mic_reading v.m o τ _) (P.mic_rate v.m o) ?_ w
    (fun β => pivot v.c (.refl v.hidden) o (P.raw v.m o τ β)) ?_ hw
  · intro β
    rw [Climate.mic_mark, one_div]
    exact hn v.c hv (P.mic v.m o τ β).piece.port _ (temp_sq_mul (P.outLab v.m o))
  · intro β
    rw [pivot]
    apply hn v.c hv
    exact pole_sq_mul (P.W v.m) o

end OAI.NumberTheory.Langlands.GaloisReciprocity.Boot

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Boot

open MeasureTheory.Langlands

/-!
# Stitch heating stubs

Draw on a large box, using boundedly many pieces with timestamps
patched to be constant on each. Stub distances combine by weighted
direct product, costs add with an overhead within the format cost.
-/

open Pitch _root_.Filter

section Sew

variable {g : Geo} {b : Pitch.Box} {A : Alphabet}

lemma bake_congr (law : g.F.SlotLaw) (x y : g.Addr → g.S.Flag A)
    (h : ∀ z : g.K.Z, z.1.toAdd ∈ b.band.region → x (g.C.tag z) = y (g.C.tag z)) :
    bake g b x = bake g b y := by
  apply dist_le_zero.mp
  refine (g.scene_sound law _).dist_draw_le x y le_rfl (fun i hi => ?_)
  rw [dist_le_zero]
  let X := g.C.cell (g.box .low b) i
  have m := (law.slot_rank X).mp hi
  have ne : ∃ z, X.thick z ≠ 0 := by
    by_contra! hn
    exact m.ne' ((X.side.mass_eq_zero_iff _).mpr (.of_forall hn))
  obtain ⟨z,hz⟩ := ne
  obtain ⟨rfl,hn⟩ := (g.C.mem_cell ..).mp hz
  exact h z ((mem_box ..).mp hn)

lemma crop_bake (law : g.F.SlotLaw) (x : g.Addr → g.S.Flag A) (t : ℝ) {c : Pitch.Box}
    (p : (g.box .low c).Starts (g.box .low b)) :
    (g.F.crop p).cut ((bake g b x).ge t) = (bake g c x).ge t := by
  have h : (g.F.crop p).flag (bake g b x) = bake g c x :=
    Scene.Local.draw (g.local_crop law p) (g.scene_sound law _) (g.scene_sound law _) x
  rw [← h, Beam.ge_flag]

theorem sew (law : g.F.SlotLaw) (reg : ∀ c : Pitch.Box, (g.box .low c).Regular)
    {ι : Type} [Fintype ι] {c : ι → Pitch.Box} (hc : ∀ i, c i ≤ b)
    (part : (g.box .low b).Partition (fun i => g.box .low (c i)))
    {n : ℕ} (hn : Fintype.card ι ≤ n) (x : g.Addr → g.S.Flag A) {t ε k : ℝ}
    (hk : 0 ≤ k) (hh : ∀ i, g.Stub (c i) ((bake g (c i) x).ge t) ε k) :
    g.Stub b ((bake g b x).ge t) ε (n*(k*2)+1) := by
  choose y hy cost using hh
  have s := law.split part
  obtain ⟨w,hw⟩ := s.onto y
  refine ⟨w,?_,?_⟩
  · rw [s.rdist_eq]
    refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (show _ ≤ ε from ?_) (s.nonneg i))).trans_eq ?_
    · have e : (g.F.proj part i).cut ((bake g b x).ge t) = (bake g (c i) x).ge t :=
        crop_bake law x t (part.mask i).starts
      rw [e, hw i]
      exact hy i
    rw [← Finset.sum_mul, part.weights_sum (box_mass_pos ..), one_mul]
  · apply (law.bill_le_proj part (reg _) (fun _ => reg _) w).trans
    rw [add_mul, one_mul, EReal.coe_add]
    apply add_le_add
    · refine (Finset.sum_le_sum (fun i _ =>
        show _ ≤ (↑(k * (2 * formatCost b) : ℝ) : EReal) from ?_)).trans ?_
      · rw [hw i]
        exact (cost i).trans (EReal.coe_le_coe (mul_le_mul_of_nonneg_left
          (format_subbox (hc i)) hk))
      rw [← ereal_coe_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        EReal.coe_le_coe_iff, mul_assoc (n:ℝ), mul_assoc k]
      have := formatCost_pos b
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    · apply EReal.coe_le_coe
      rw [Geo.box, box_low_mass, box_low_otherMass]
      exact format_mass b

end Sew

namespace Patch

variable {m : ℕ} {δ : ℝ} {n : ℕ} {b : Pitch.Box} (p : Patch m δ n b.band)

def piece (i : p.idx) : Pitch.Box := { b with band := p.band i }

lemma le (i : p.idx) : p.piece i ≤ b := ⟨p.sub i,le_rfl⟩

lemma region (i : p.idx) : (p.band i).region ⊆ b.band.region :=
  Set.Ioc_subset_Ioc (p.sub i).1 (p.sub i).2

lemma part (K : Sky) :
    (box K .low b).Partition (fun i => box K .low (p.piece i)) := by
  have eq (i) (z : K.Z) (hz : z.1.toAdd ∈ (p.band i).region) :
      (box K .low (p.piece i)).thick z = (box K .low b).thick z := by
    rw [box_thick, box_thick, Box.profile_apply, Box.profile_apply, ite_eq_left,
      ite_eq_left (p.region i hz)]
    · rfl
    · exact hz
  refine ⟨fun _ => rfl, fun i => .of_forall (fun z hz => eq i z ((mem_box ..).mp hz)),
    .of_forall fun z => ?_⟩
  by_cases hz : z.1.toAdd ∈ b.band.region
  · obtain ⟨i,hi,un⟩ := p.partition _ hz
    rw [Fintype.sum_eq_single i]
    · exact (eq i z hi).symm
    intro j hj
    exact not_ne_iff.mp fun h => hj (un _ ((mem_box ..).mp h))
  rw [Finset.sum_eq_zero]
  · exact not_ne_iff.mp fun h => hz ((mem_box ..).mp h)
  exact fun i _ => not_ne_iff.mp fun h => hz (p.region i ((mem_box ..).mp h))

end Patch

open Fwd Fwd.E

private lemma mid_ok (s : Scale) (h : 2 ≤ s.M) {b : Pitch.Box} (hb : s.Mid b)
    {x} (hx : x ∈ b.band.region) :
    Packet.ok s.m x := by
  have hm : 1 ≤ s.M := by linarith
  have hw : 2*s.M^70 ≤ s.M^79 := calc
    _ ≤ s.M^70 * s.M := by rw [mul_comm]; gcongr
    _ ≤ _ := by rw [← pow_succ]; gcongr; norm_num
  change |x| ≤ s.M^79
  rw [abs_le]
  exact ⟨(neg_le_neg hw).trans (hb.left.trans hx.1.le),
    (hx.2.trans hb.right).trans ((neg_nonpos.mpr (by positivity)).trans (by positivity))⟩

theorem stitch [PeriodRings] (hn : Normal) {P : Seed} (R : P.Registry)
    {d e} (hd : 0 < d) (he : 0 < e) (o : Ori) (k : Bool) (t : ℝ)
    {ε δ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ C > 0, ∀ᶠ m in atTop, ∀ (v : Station P), v.m = m → Fuel R d e v →
      ∀ b : Pitch.Box, v.Mid b → ∃ τ : v.g.Addr → ℝ, (∀ a, |τ a - v.stamp a| ≤ δ) ∧
        v.g.Stub b ((bake v.g b (fun a => panel v o k (τ a) a)).ge t) ε C := by
  obtain ⟨n,hn'⟩ := exists_nat_gt (bandwidth / (δ/2))
  obtain ⟨c,hc,G⟩ := glows hn R hd he o k t hε
  refine ⟨n * (c*2) + 1, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2:ℝ)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (δ/4)⁻¹)] with m hm hm'
  rintro v rfl f b hb
  have mp : 0 < v.m := by exact_mod_cast (show (0:ℝ) < v.m by linarith)
  have hs : b.band.len ≤ n * (δ/2) :=
    b.band.len_le.trans ((div_lt_iff₀ (by positivity)).mp hn').le
  have ok {x} := mid_ok _ hm hb (x := x)
  obtain ⟨p⟩ := patch mp hδ ((inv_le_comm₀ (by positivity) (by positivity)).mpr hm') hs
    (fun _ h => ok h)
  let τ := p.coarse ∘ f.bin
  have law := f.fit.sound.toSlotLaw
  refine ⟨τ,fun a => ?_,sew law (fun _ => (f.energy _).1)
    p.le (p.part _) p.card _ hc.le (fun i => ?_)⟩
  · rw [f.time]
    exact p.near _
  rw [bake_congr law _ (panel v o k (p.band i).hi)]
  · exact G v f mp _ (fun _ h => ok (p.region i h)) _
  intro z hz
  have eq : τ (v.g.C.tag z) = (p.band i).hi := by
    rw [show τ = p.coarse ∘ f.bin from rfl, Function.comp_apply,
      (f.label z (ok (p.region i hz))).1]
    exact p.reads i _ hz
  rw [eq]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Boot
