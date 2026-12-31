module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Camera.Fountain
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Inbox
import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.JetLogic
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-!
# Ordinary winners supply an entire surface

All tiers at once, through any mask. To prove camera revenue
it suffices to price a secant for the surface envelopes here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open CategoryTheory.Langlands

open Filter Topology Camera

variable {I : Type} {sites : I → Type}

def watershed (U : UFrame I) (ok : ℕ → ∀ i, sites i → Prop) :=
  ⋃ n, U.sees {x | ok n x.1 x.2}

lemma watered (U : UFrame I) (ok : ℕ → ∀ i, sites i → Prop) :
    IsOpen (watershed U ok) := isOpen_iUnion fun _ => (U.isClopen_sees _).isOpen

variable {U : UFrame I} {ok : ℕ → ∀ i, sites i → Prop}
  [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {c : Capsule C sites} (hc : c.Valid U) (v : Viewport U)

abbrev roll (a : ∀ i, Camera (c.bundle i)) :=
  (c.book hc v).mask (feed v.W a)

variable [Serre.Available.{0}]

abbrev pool (a : ∀ i, Camera (c.bundle i)) :=
  (roll hc v a).book.surface

variable {x : ∀ i, c.Cuts i} {r : ℝ}

lemma watered_cover
    (h : Ordinary.Hits U c.mass (c.inbox ok) x)
    (hr : (c.sound v).Rate x r) (d : ℝ) :
    (c.book hc v).book.surface.Covers ((c.sound v).tube v.W x d) (watershed U ok)
      (fun _ => d) := by
  rcases le_or_gt d 0 with hd | hd
  · exact Surface.covers_free _ (fun _ _ => hd)
  refine Surface.covers_iUnion.mpr fun n => SaleBook.Tight.covers ?_ (hr.shows v.W _)
  intro ε he
  filter_upwards [h n _ (div_pos he hd),v.wide d] with i hi wi z
  have p := v.width_pos i
  have m := c.mass_pos i
  change gap _ _ ≤ ε * (v.width i * c.mass i)
  by_cases k : (⟨i,z⟩ : Σ i, sites i) ∈ {x | ok n x.1 x.2}
  · rw [Set.indicator_of_mem k]
    change gap (genTail _ (v.width i * d) _) (genTail _ (v.width i * d) _) ≤ _
    rw [genTail_of_le wi, genTail_of_le wi]
    refine (Mor.gap_push ..).trans ((PointJob.scaledGap _ _ (mul_pos p hd).le).trans
      ((mul_le_mul_of_nonneg_left (hi _ ⟨_,k,rfl⟩) (mul_pos p hd).le).trans_eq ?_))
    field_simp
  rw [Set.indicator_of_notMem k,(c.book hc v).item_free i z le_rfl,gap_eq_zero.mpr bot_le]
  positivity

variable [U.CI] (a : ∀ i, Camera (c.bundle i))

lemma watered_rich
    (h : Ordinary.Hits U c.mass (c.inbox ok) x)
    (hr : (c.sound v).Rate x r) :
    (c.book hc v).book.surface.Rich (watershed U ok) :=
  OrderSheet.rich_of_covers fun _ => ⟨_,watered_cover hc v h hr _⟩

lemma full_pool
    (h : Ordinary.Hits U c.mass (c.inbox ok) x)
    (hr : (c.sound v).Rate x r) :
    (pool hc v a).Rich (watershed U ok) :=
  SaleBook.mask_rich _ (watered_rich hc v h hr)

lemma quenches
    (h : Ordinary.Hits U c.mass (c.inbox ok) x)
    (hr : (c.sound v).Rate x r) (d) :
    (pool hc v a).env (watershed U ok) (fun _ => d) ≤ tint (c.sound v) v.W x a d := by
  have e := Soft.const (watered U ok) d
  have f := (watered_rich hc v h hr).forms e
  unfold pool roll
  rw [(SaleBook.mask_forms (feed v.W a) e f).env]
  exact Sound.printPic_mono _ _ (f.le (watered_cover hc v h hr d))

def Freshet {X L : Type*} [TopologicalSpace X]
    [Lattice L] [Ranked L] [Lowers L] [OrderBot L]
    (P : Surface X L) (D : Set X) (price : ℝ) :=
  P.Rich D → ∀ b > 0, ∀ q < price, ∃ d ∈ Set.Ioo 0 b, ∃ t > 0,
    t*q < clip (P.env D (fun _ => d)) ⊥ t

lemma flooded (hw : ∀ i, v.width i = 1)
    (hp : c.Paid U ok r)
    (hv : ∃ x, c.Award U ok r x)
    (price) (h : Freshet (pool hc v a) (watershed U ok) price)
    (hx : Ordinary.Hits U c.mass (c.inbox ok) x)
    (b : ℝ) (hb : 0 < b) (ε) (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ z ≥ b,
      z * ((price - ε)*c.unit i) ≤ rk ((a i).push z (genRed z (x i))) := by
  obtain ⟨y,hy⟩ := hv
  have t := hy.inf_hits hx
  have rr : (c.sound v).Rate (y ⊓ x) r :=
    t.tendsto hp.lower (.of_forall c.unit_pos)
  suffices ∀ᶠ i in U.f, ∀ z ≥ b, z * ((price - ε)*c.unit i) ≤
      rk ((a i).push z (genRed z ((y ⊓ x) i))) by
    exact this.mono fun i hi z hz => (hi z hz).trans
      (rk_mono (Mor.push_mono _ (genRed_mono z inf_le_right)))
  refine revenues (c.sound v) v.W _ _ rr hw ?_ price ?_ hb he
  · intro d; simpa only [hw,one_mul] using v.wide d
  intro m hm q hq
  obtain ⟨d,hd,s,hs,k⟩ := h (full_pool hc v a t.hits rr) m hm q hq
  exact ⟨d,hd,s,hs,k.trans_le (clip_mono_left (quenches hc v a t.hits rr d) ..)⟩
