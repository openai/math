module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Port.WingTable
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Unclip
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous

/-!
# Lifting the active pressure secant

Apply the passive residue estimates along a weave of passive chips
and transmit the fastest chip's array.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open CategoryTheory.Langlands
open Lab FieldSetup
open scoped Ac

lemma sup_attach {ι : Type*} {B : Type*} [SemilatticeSup B] [OrderBot B]
    (s : Finset ι) (x : ι → B) :
    (Finset.univ.sup fun a : s => x a.val) = s.sup x :=
  le_antisymm
    (Finset.sup_le fun a _ => Finset.le_sup a.property)
    (Finset.sup_le fun a h => Finset.le_sup (f := fun a : s => x a.val) (Finset.mem_univ ⟨a,h⟩))

lemma gap_up [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
    [LengthComplete C] {A : FB C} {h H W : ℝ} (hh : h ≤ H) (hW : H ≤ W)
    {ι : Type*} (s : Finset ι) (x : ι → Sb (gen C A)) :
    gap (s.sup fun a => genTail W H (x a)) (s.sup fun a => genTail W h (x a)) =
    gap (s.sup fun a => genTail H H (x a)) (s.sup fun a => genTail H h (x a)) := by
  rw [← gap_push (monic_up A hW)]
  simp only [Rates.push_fin_sup, genTail_up hh hW, genTail_up le_rfl hW]

namespace Port.Table

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type*}
  {r : Station I l y} {A : Badges}
  {t : Port r A} {Q : Gears} {n : ℕ} {ε cost : ℝ}
  [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {C : Ac.{0}}
  [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

variable [LocalCore C] [SemTensor C] [TailTensor C] [VelocityKit.{0}]
  {v : Vocalist R p C}
  (T : t.Table v.vox Q n ε cost) (P : Reserve)

/-- At least passive fee product times `(1-ε)wind` survives for free. -/
lemma gap_on (hv : v.Valid) {D : Type*} [Fintype D] (x : D → t.q.Pair) (hx : ∀ i, (x i).Tier n)
    (h : ℝ) {H : ℝ} (hH : 0 < H) :
    let a (c : ℝ) := Finset.univ.sup fun i =>
      genTail H c (v.vox.chip (r.x t.lead) (P.bits t.lead)
        (((x i).site (t.side t.lead)).songs (t.color t.lead) (t.m t.lead)) (t.score t.lead))
    let b (c : ℝ) := Finset.univ.sup fun ij : D × T.Entries =>
      genTail H c (r.cut v.vox P A t.i (t.land (x ij.1) (T.route ij.2)))
    ((1-ε) * t.wind Q * ∏ a : t.Rest, t.fee P a.val) * gap (a H) (a h) ≤ gap (b H) (b h) := by
  have := hv.scalar
  let lab (a : A) := S.chassis.keptLab R (r.x a) (t.m a) (P.bits a)
  obtain ⟨L,⟨parts⟩⟩ := Parts.exists_parts (fun a : t.Rest => lab a.val)
  let passive0 (i : D) (a : t.Rest) (g : Offset S.n F) :
      Sb (gen C (v.rep.wire (lab a.val))) :=
    v.vox.chip (r.x a.val) (P.bits a.val)
      ((((x i).site (t.side a.val)).offset g).songs (t.color a.val) (t.m a.val)) (t.score a.val)
  let passive (i : D) (j : T.Entries) : Sb (gen C (v.rep.wire L)) :=
    v.rep.fiber.sub.weave parts (fun a => passive0 i a (j a).val)
  let rate (a : t.Rest) := (1-T.δ) * t.fac Q a.val * t.fee P a.val
  have hp (i : D) : Fills (passive i) (∏ a, rate a) := by
    refine weave_fills v.rep (hv.vocal.length _) parts
      (fun a (g : T.tray a) => passive0 i a g.val) rate ?_ ?_
    · intro a d hd
      rw [sup_attach _ (fun g => genRed d (passive0 i a g))]
      exact (T.flap _ (hx i) a).chip _ rfl hd
    · intro a
      exact mul_pos (mul_pos (sub_pos.mpr T.lt) (t.fac_pos _ _)) (TrimBits.quota_pos ..)
  let active (i : D) : Sb (gen C (v.rep.wire (lab t.lead))) :=
    v.vox.chip (r.x t.lead) (P.bits t.lead)
      (((x i).site (t.side t.lead)).songs (t.color t.lead) (t.m t.lead)) (t.score t.lead)
  let hooks : Parts _ lab := r.hooks R P A t.i
  intro a b
  refine le_trans ?_ (gap_woven hH hp active
    (fun ij => r.cut v.vox P A t.i (t.land (x ij.1) (T.route ij.2)))
    (clipIso hooks t.lead parts v.rep) ?_ h H)
  · refine mul_le_mul_of_nonneg_right ?_ (gap_nonneg (a H) (a h))
    simp only [rate, Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right T.trim (t.wind_pos _).le)
      (Finset.prod_nonneg fun _ _ => (TrimBits.quota_pos ..).le)
  · intro i j
    let payload (a : A) : Sb (gen C (v.rep.wire (lab a))) :=
      v.vox.chip (r.x a) (P.bits a) (r.joints A t.i (t.land (x i) (T.route j)) a) (t.score a)
    have e : (fun a : t.Rest => payload a.val) = fun a => passive0 i a (j a).val := by
      funext a
      unfold payload
      rw [joints, offset]
    have e' : payload t.lead = active i := by
      unfold payload
      rw [Port.active]
    refine (r.cut_chip P A t.i v.vox (t.land (x i) (T.route j))).trans ?_
    have hh := fiber_unclip hooks t.lead parts v.rep payload
    rw [e, e'] at hh
    exact hh


open scoped Classical in
@[expose]
noncomputable def sorties (t : Port r A) (s : Finset t.q.Pair)
    (tray : t.Rest → Finset (Offset S.n F)) : Finset (r.poses A t.i) :=
  Finset.univ.image fun ij : s × (∀ a, ↥(tray a)) =>
    t.land ij.1 (fun a => (ij.2 a).val)

lemma input_sorties (ok : S.OkLie) (hv : v.Valid) (hc : 0 < cost) (hε : ε < 1)
    (s : Finset t.q.Pair) (hx : ∀ x ∈ s, x.Tier n) {h H count target : ℝ} (hH : 0 < H) (hh : h ≤ H)
    (hs : r.InkInput v.vox Q P t.lead t.i s h H count target) :
    let lots := sorties t s T.tray
    let scale := P.unit A Q (r.s t.i) r.x t.m * (r.s t.i).sigma A
    (∀ X ∈ lots, r.Allows A n t.i X ∧ X.pair t.z ∈ s ∧ X.offset t.lead = 1) ∧
    lots.card * r.quota P A t.i ≤ cost * count * scale ∧
    ∀ W ≥ H,
      let pack (a : ℝ) := lots.sup fun X => genTail W a (r.cut v.vox P A t.i X)
      (1-ε) * target * scale ≤ gap (pack H) (pack h) := by
  classical
  rcases hs with ⟨hc',hg⟩
  change s.card ≤ count * t.spark Q at hc'
  intro lots
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨⟨i,j⟩,-,rfl⟩ := Finset.mem_image.mp hX
    exact ⟨T.allows ok j (hx _ i.property), i.property, t.zero ..⟩
  · rw [unit_sigma]
    calc
      _ ≤ (s.card * (cost * t.wind Q)) * r.quota P A t.i := by
        refine mul_le_mul_of_nonneg_right ?_ (t.quota_pos _).le
        refine le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left T.card (by positivity)
      _ ≤ ((count * t.spark Q) * (cost * t.wind Q)) * r.quota P A t.i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc'
            (mul_nonneg hc.le (t.wind_pos _).le)) (t.quota_pos _).le
      _ = _ := by ring
  · intro W hW
    dsimp only
    rw [gap_up hh hW lots (r.cut v.vox P A t.i), unit_sigma]
    unfold lots sorties
    rw [Finset.sup_image, Finset.sup_image]
    refine le_trans ?_ (T.gap_on P hv (fun i : s => i.val)
      (fun i => hx _ i.property) h hH)
    dsimp only at hg
    rw [← sup_attach s, ← sup_attach s] at hg
    change target * (t.fee P t.lead * t.spark Q) ≤ _ at hg
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hε.le) (t.wind_pos _).le)
      (Finset.prod_nonneg fun _ _ => (TrimBits.quota_pos ..).le)))
    rw [t.quota_eq]
    exact le_of_eq (by ring)

include T in
lemma input (ok : S.OkLie) (hv : v.Valid) (hc : 0 < cost) (hε : ε < 1)
    (s : Finset t.q.Pair) (hx : ∀ x ∈ s, x.Tier n) {h H count target : ℝ} (hH : 0 < H) (hh : h ≤ H)
    (hs : r.InkInput v.vox Q P t.lead t.i s h H count target) :
    ∃ lots : Finset (r.poses A t.i),
      let scale := P.unit A Q (r.s t.i) r.x t.m * (r.s t.i).sigma A
      (∀ X ∈ lots, r.Allows A n t.i X ∧ X.pair t.z ∈ s) ∧
      lots.card * r.quota P A t.i ≤ cost * count * scale ∧
      ∀ W ≥ H,
        let pack (a : ℝ) := lots.sup fun X => genTail W a (r.cut v.vox P A t.i X)
        (1-ε) * target * scale ≤ gap (pack H) (pack h) := by
  obtain ⟨h,rest⟩ := T.input_sorties P ok hv hc hε s hx hH hh hs
  exact ⟨_,fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩,rest⟩

end Port.Table

lemma wings [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
    {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {f : Fleet R p} (rig : f.Rigorous) (ok : S.OkLie)
    (open_ : ∀ (Y : S.QuakeShape) s, IsOpen {t | Ordered p Y s t}) (hf : f.Flaps l) :
    f.Wings l := by
  unfold Fleet.Wings
  dsimp only
  intro I U y r A hr z hz ε he he'
  obtain ⟨c,hc,h⟩ := Port.table hf hr open_ he
  refine ⟨c,hc,fun n => ?_⟩
  filter_upwards [h n] with i hi
  intro C _ _ _ _ _ _ _ D hD P b hb hb' s hx _ _ _ _ hH hh hs
  obtain ⟨v,rfl,hv⟩ := rig.represented hD
  let t : Port r A := ⟨i,⟨z,by simp [hz]⟩,hz,⟨b,hb⟩,hb'⟩
  obtain ⟨T⟩ := hi t rfl _ hD
  exact T.input P ok hv hc he' s hx hH hh hs

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
