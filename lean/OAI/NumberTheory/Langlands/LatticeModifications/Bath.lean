module

public import OAI.NumberTheory.Langlands.LatticeModifications.Monument
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shelf
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quorum
import OAI.NumberTheory.Langlands.LatticeModifications.BrocadeInvoice

/-!
# Plumbing for fountains

Transfer basin prices from a Birch to the Crown. The cost and depth
assertions form a single GeoBond on the province. For a fixed coast
one margin of prices works simultaneously over widths obtained from a
given compact radius.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

private lemma amounts [HaveLocale] (l : S.Scope p) (I : Type) [Fintype I] [DecidableEq I] :
    letI := (l.setting I).action
    (l.trace I).Amounts (l.setting I).plaques.μ := by
  let := (l.setting I).action
  intro s hs f eq
  refine (l.trace_amount I s hs f ?_).symm
  intro d
  rw [eq]
  let P := (l.setting I).plaques
  change (P.extend s).indicator (fun _ => 1) (P.diagram d) = _
  have h : P.diagram d ∈ P.extend s ↔ d ∈ s := by
    rw [← Set.mem_preimage, P.diagram_preimage_extend hs]
  simp only [Set.indicator]
  classical
  exact if_congr h rfl rfl

private lemma note {R : Roster} {S : Shape R} {A : Ordnance S} {p : A.Birch}
    {w : A.Epoch} {a : Aperture S}
    (h : p.Sells w A.D.plaques.μ a) {b : Basin A.D S} {X e} (hb : p.tells X e b)
    (hc : (w.ledger.crop X).Honest) {τ : ℝ} (ht : 0 < τ)
    (hm : ∀ i j, τ ≤ b.w i j) :
    X.farm.Note A.depth (w.ledger.crop X) b.cap (a.rate b.y * τ)
      (fun _ => b.censusRank) e where
  pos := (h.valid hb).cap_pos
  aperture := mul_pos (a.pos _) ht
  bounds := h.range hb
  fund := by
    rw [← map_smul]
    exact h.zone hb (mul_pos (a.pos _) ht).le
      fun _ _ => mul_le_mul_of_nonneg_left (hm _ _) (a.pos _).le
  continuous _ := b.continuous_censusRank
  pay x y := by
    have v := hc.delta_segment A.depth (X.farm.hrz x) 0 e y
    simp only [zero_add] at v
    rw [← intervalIntegral.integral_const_mul]
    exact v.trans (intervalIntegral.integral_congr (fun z _ => h.rank hb z x))

variable [HaveLocale] {r : Reservoir} {c : Census}

private lemma streams {l : S.Scope p} (g : Rise l Unit) (ord : g.Ordinary)
    (accept : ∀ {D : Diadem g} {k : Crown D},
      c.accept k → r.accept (A := D.A) (l.trace Unit) k.epoch)
    (a : Aperture (g.shape g.base)) (ha : r.Stocks a) :
    ∃ j : g.Jet c, ∀ y z, a.rate y = a.rate z → ∀ K, j.rate y K = j.rate z K := by
  have : ∀ K, ∃ d > (0 : ℝ), g.DyeRadius K →
      ∀ κ > 0, ∀ t ∈ K, ∀ i, ∀ y ∈ Set.Icc 0 (d*κ),
        g.Region κ (S.clock.ink i t) y := by
    intro K
    by_cases h : g.DyeRadius K
    · obtain ⟨d,hd,hd'⟩ := g.region_ink ord h.compact h.bold
      exact ⟨d,hd,fun _ => hd'⟩
    · exact ⟨1,one_pos,fun e => absurd e h⟩
  choose d pos cheap using this
  refine ⟨⟨fun y K => d K * a.rate y, fun y K => mul_pos (pos K) (a.pos y), ?_⟩,
    fun _ _ h K => congrArg (d K * ·) h⟩
  rintro D k ok ⟨z,hz⟩ b bv mild τ hτ w
  have t : D.A.Tuned := (D.stamp.active _ _ _ _ hz).tuned
  obtain ⟨p, sell⟩ := ha t (accept ok) (amounts l Unit)
  have : Nonempty D.A.Rig := ⟨k.nonempty.choose⟩
  have : IsDirectedOrder D.A.Rig := ⟨k.epoch.armed.upper⟩
  obtain ⟨X, e, he⟩ := (sell.issues bv mild).exists
  have nb := note sell he (k.crop_honest X) hτ w
  refine ⟨k.fee X (k.ordinary ord X) e, _, k.note_geoBond ord _ nb, ?_, ?_⟩
  · intro K hK t ht i y hy
    rw [mul_assoc] at hy
    exact cheap K hK _ nb.aperture t ht i y hy
  · intro z hz x
    rw [k.province_site, k.fee_read hz, sell.read he (D.stamp.active _ _ _ _ hz)]
    exact bv.stoneHeight_diagram _ (Rise.label _)

public lemma Census.fountain_of_stocked (stock : r.Stocked)
    (accept : ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} {g : Rise l Unit} {D : Diadem g} {k : Crown D},
      c.accept k → r.accept (A := D.A) (l.trace Unit) k.epoch) :
    c.Fountain := by
  intro F _ _ S p l g ord
  obtain ⟨a, ha⟩ := stock (g.shape g.base)
  obtain ⟨j, -⟩ := streams g ord accept a ha
  exact ⟨j.rate, j.pos, j.sell⟩

public lemma Census.geyser_of_stocked
    (stock : ∀ {R : Roster} (S : Shape R), ∃ a : Aperture S,
      (∀ x y, a.rate x = a.rate y) ∧ r.Stocks a)
    (accept : ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} {g : Rise l Unit} {D : Diadem g} {k : Crown D},
      c.accept k → r.accept (A := D.A) (l.trace Unit) k.epoch) :
    c.Geyser := by
  intro F _ _ S p l g ord
  obtain ⟨a, h, ha⟩ := stock (g.shape g.base)
  obtain ⟨j, hj⟩ := streams g ord accept a ha
  exact ⟨j, fun y z => hj y z (h y z)⟩

end OAI.NumberTheory.Langlands.LatticeModifications
