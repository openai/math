module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Lattice
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.BulletPass
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-!
# Assay of the visible rack
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

open Supply ArithmeticShtukas
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}

namespace Bullet
variable {b : I → Bullet B} {x : Stock b l y}
variable {A : Badges} {z : I → Badge → ℕ} {f : Face} {r : ℝ}

variable (b x A z U)

abbrev lots : I → Sigils := Tender.lot A z

abbrev cost (i : I) := (lots A z i).mass

abbrev rate (i : I) := (x i).t.unit B.gears (lots A z i)

abbrev boxes (i : I) := (b i).rack (x i) (lots A z i)

def Test (r : ℝ) (p : stockBid b A z S) :=
  Ordinary.Valid U (cost A z) (rate b x A z) r (boxes b x A z) p

variable {b x A z U}

lemma auth_iff (s : ∀ i, (b i).Visible (x i)) (p : stockBid b A z S) :
    Shed.Auth B.gears x z A U r (fun i => (b i).map (p i)) ↔
      Test U b x A z r p := by
  unfold Shed.Auth Capsule.Award Test
  rw [funext (Shed.cap_mass B.gears x z A), funext (Shed.cap_unit B.gears x z A),
    funext fun i => funext (inbox_eq (x := x) (z := z) (A := A) i)]
  constructor <;> intro h <;> constructor
  · intro ε he
    filter_upwards [h.fits ε he] with i hi
    exact ((b i).rk_map _).ge.trans hi
  · intro n ε he
    filter_upwards [h.hits n ε he] with i hi q hq
    exact ((b i).showIn.gap_app q (p i)).ge.trans (hi _ hq)
  · intro ε he
    filter_upwards [h.fits ε he] with i hi
    exact ((b i).rk_map _).le.trans hi
  · intro n ε he
    filter_upwards [h.hits n ε he] with i hi q hq
    obtain ⟨q,hq,rfl⟩ := (s i).rect_of hq
    exact ((b i).showIn.gap_app q (p i)).le.trans (hi q hq)

lemma pass_test_iff (s : ∀ i, (b i).Visible (x i)) (h : Volume b x A U r)
    (p : stockBid b A z S) :
    Tender.Pass (purse b x) U A z p ↔ Test U b x A z r p :=
  (pass_iff (fun i => (s i).toSound) h p).trans (auth_iff s p)

lemma meets_iff (s : ∀ i, (b i).Visible (x i)) (p : stockBid b A z S) :
    Meets b x A z U r p ↔
      Tendsto (fun i => rk (p i) / rate b x A z i) U.f (𝓝 r) ∧
      Ordinary.Hits U (cost A z) (boxes b x A z) p := by
  have eq (i) :
      rk ((b i).map (p i)) / (cap b x A z).unit i = rk (p i) / rate b x A z i :=
    congrArg₂ (· / ·) ((b i).rk_map _) (Shed.cap_unit ..)
  constructor
  · rintro ⟨h,g⟩
    rw [funext eq] at h
    exact ⟨h, ((auth_iff s p).mp g).hits⟩
  · rintro ⟨h,g⟩
    exact ⟨by rwa [funext eq], (auth_iff s p).mpr
      ⟨Ordinary.Fits.of_tendsto (.of_forall fun _ => Terrain.unit_pos ..) h, g⟩⟩

lemma meets_single (h : Funds b x U f) {A} {z} (w : Tender.Rate U f A z)
    (p : stockBid b A z S)
    (k : Agenda.Pass (Tender.agendas (purse b x)) U (Tender.lot A z) p) :
    ∃ r, Volume b x A U r ∧ Meets b x A z U r p := by
  obtain ⟨r,v,g⟩ := h.solvent _ _ w
  have ha := (pass_iff (fun i => (h.visible i).toSound) v p).mp
    ((Tender.pass_iff.mp k) w.single)
  exact ⟨r,v,
    Ordinary.Valid.tendsto ha g.paid.lower (.of_forall (cap b x A z).unit_pos), ha⟩

def Bounded (U : UFrame I) (b : I → Bullet B) (x : Stock b l y)
    (A : Badges) (z : I → Badge → ℕ) :=
  ∃ c : ℝ, ∀ᶠ i in U.f, ∀ n, ∀ p ∈ boxes b x A z i n, rk p ≤ c * cost A z i

lemma bounded_of (g : (cap b x A z).Efficient U) : Bounded U b x A z := by
  refine ⟨2,?_⟩
  filter_upwards [g 2 (by norm_num)] with i hi n p hp
  rw [← (b i).rk_map]
  have hm : (b i).map p ∈ (cap b x A z).inbox (Shed.tier x z A) i n := by
    rw [inbox_eq]
    exact hp
  obtain ⟨P,_,e⟩ := hm
  rw [← e]
  exact (hi P).trans_eq (congrArg _ (Shed.cap_mass ..))

open Finset

omit [GenericKit] in
/-- Induction over nonempty sets of slots (split as in Tender.Pools). -/
lemma by_slots {motive : Badges → Prop}
    (single : ∀ A : Badges, A.slots.card = 1 → motive A)
    (pair : ∀ D E A : Badges, CatWords D E A → Disjoint D.slots E.slots →
      D.Nonempty → E.Nonempty → motive D → motive E → motive A)
    (hne : A.Nonempty) :
    motive A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨j,hj⟩ := hne
    let D := Badges.atSlot A j.slot
    have jd : j ∈ D := Badges.mem_atSlot.mpr ⟨hj,rfl⟩
    have dn : D.Nonempty := ⟨j,jd⟩
    have d : D ⊆ A := fun _ h => (Badges.mem_atSlot.mp h).1
    have e : D.slots = {j.slot} := by
      ext k
      simp only [Badges.slots, mem_image, mem_singleton]
      exact ⟨by rintro ⟨x,h,rfl⟩; exact (Badges.mem_atSlot.mp h).2,
        fun h => ⟨_,jd,h.symm⟩⟩
    have hD := single D (by rw [e]; simp)
    by_cases ed : D = A
    · rwa [ed] at hD
    have en : (A \ D).Nonempty :=
      sdiff_nonempty.mpr fun k => ed (Finset.Subset.antisymm d k)
    refine pair D _ _ ⟨disjoint_sdiff,union_sdiff_of_subset d⟩ ?_ dn en hD
      (ih _ ⟨sdiff_subset,fun k => (Finset.mem_sdiff.mp (k hj)).2 jd⟩ en)
    rw [e,disjoint_singleton_left]
    simp only [Badges.slots,mem_image,Finset.mem_sdiff]
    rintro ⟨x,⟨a,n⟩,hx⟩
    exact n (Badges.mem_atSlot.mpr ⟨a,hx⟩)

end Bullet
end OAI.NumberTheory.Langlands.LatticeModifications.Place
