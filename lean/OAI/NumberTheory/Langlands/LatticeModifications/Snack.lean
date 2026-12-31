module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bite
public import OAI.NumberTheory.Langlands.LatticeModifications.AnchorBoard
import OAI.NumberTheory.Langlands.LatticeModifications.SaleBook.Listen

/-!
# Reading a bite through coverage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}
open Anchor Filter _root_.Topology

variable {U : UFrame I} [U.CI] {J : Type} {V : UFrame J}

namespace Capsule
variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]

lemma transferCover {sites : I → Type} {c : Capsule C sites} {hc : c.Valid U} {v : Viewport U}
    {s : Set (Σ i, sites i)} {k j} (cover : (c.book hc v).book.surface.Covers k (U.sees s) (fun _ => j))
    (r : V.Reindex U) :
    ∃ k', ((c.reindex r).book (hc.reindex r.tendsto) (v.reindex r)).book.surface.Covers k'
      (V.sees {p | ⟨r p.1,p.2⟩ ∈ s}) (fun _ => j) ∧ ∀ a, clip k' ⊥ a = clip k ⊥ a := by
  obtain ⟨x,sh,fit⟩ := SaleBook.covers_iff.mp cover
  let S := (c.reindex r).sound (v.reindex r)
  let y : ∀ i, Sb ((c.reindex r).bus (v.reindex r) i) := fun i => x (r i)
  have s' : S.Shows y (S.capture y) := by
    obtain ⟨b,p⟩ := ((c.sound v).sub_lt_top_iff x).mp (by rw [sh.val]; exact k.lt)
    exact S.shows_capture y ⟨b, r.tendsto.eventually p⟩
  refine ⟨_, SaleBook.Fits.covers (fun ε pos => r.tendsto.eventually (fit ε pos)) s', fun a => ?_⟩
  simp only [clip, gap, inf_bot_eq, sub_sub_sub_cancel_right]
  exact tendsto_nhds_unique (s'.tendsto.sub (s'.lower a).tendsto)
    ((sh.tendsto.sub (sh.lower a).tendsto).comp r.tendsto)

end Capsule

namespace Link.Patch
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable [Serre.Available.{0}] {f : Fleet R p} {L : Patch l}
  {d δ j ε t a : ℝ} {n : ℕ} {Ω : Plaque S}
  {r : Station I l y} {A : Badges}

lemma Nibble.direct_clip (w : L.Nibble f d δ j ε Ω t a n)
    (T : f.Round I) (hr : r.Valid U A) (around : L.Around d δ r A) (h : T.Valid r U A)
    (v : Viewport U) (hv : ∀ i, v.width i = 1)
    {k} (e : ((T.cap r A).book h v).book.surface.Covers k
      (r.inlet A v (r.berth U A n) L.base L.arm L.w t Ω) (fun _ => j*t)) :
    a * (r.s0.sigma A * area Ω * (L.volume j - ε)) ≤ clip k ⊥ a := by
  have g : (T.cap r A).HasReel h v (r.berth U A n) L.base L.arm L.w t Ω (j*t) :=
    OrderSheet.forms_of_covers
      (Soft.const (Station.isOpen_link_inlet (r.isOpen_berth ..)) _) e
  exact (w T hr around h v hv g).trans (clip_mono_left (g.forms.le e) _ _)
lemma Nibble.pays (w : L.Nibble f d δ j ε Ω t a n)
    [V.CI] (g : V.Reindex U)
    (T : f.Round I) (hr : r.Valid U A) (around : L.Around d δ (r.reindex g) A) (h : T.Valid r U A)
    (v : Viewport U) (hv : ∀ i, v.width i = 1)
    {k} (e : ((T.cap r A).book h v).book.surface.Covers k
      (r.inlet A v (r.berth U A n) L.base L.arm L.w t Ω) (fun _ => j*t)) :
    a * (r.s0.sigma A * area Ω * (L.volume j - ε)) ≤ clip k ⊥ a := by
  unfold Station.inlet Station.berth at e
  rw [← UFrame.sees_inter] at e
  obtain ⟨k',cov,eq⟩ := Capsule.transferCover e g
  rw [← eq]
  apply w.direct_clip (T.reindex g) (hr.reindex g) around
    (h.reindex g.tendsto) (v.reindex g) (fun _ => hv _)
  unfold Station.inlet Station.berth
  rw [← UFrame.sees_inter]
  intro x hx
  refine cov x ?_
  filter_upwards [hx] with z hz
  obtain ⟨⟨ok,moored⟩,c⟩ := hz
  exact ⟨⟨⟨ok.tier,ok.inside⟩,moored⟩,c⟩

end Link.Patch

namespace Capsule
variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]
variable {sites : I → Type} (c : Capsule C sites)
  {α : Type*} (s : Finset α)
  {v : Viewport U}
  {u : α → ∀ i, Sb (gen _ (c.bundle i))}

omit [U.CI] in
lemma span_debt (hv : ∀ i, v.width i = 1)
    (rate : ∀ j, ∃ r, (c.sound v).Rate (u j) r)
    {a w r : ℝ} (pos : 0 < a)
    (bound : a * r ≤ clip (s.sup fun j => (c.sound v).tube v.W (u j) w) ⊥ a) :
    ∀ r' < r, ∀ᶠ i in U.f, r' ≤
      (Anchor.stack s (fun j => u j i) w - Anchor.stack s (fun j => u j i) (w-a)) / a / c.unit i := by
  intro r' lt
  have hi := (c.tendsto_increment s hv rate w pos.le).eventually
      (le_mem_nhds ((mul_lt_mul_of_pos_left lt pos).trans_le bound))
  filter_upwards [hi] with i hi
  rw [div_right_comm,le_div_iff₀' pos, sub_div]
  exact hi

end Capsule
end OAI.NumberTheory.Langlands.LatticeModifications
