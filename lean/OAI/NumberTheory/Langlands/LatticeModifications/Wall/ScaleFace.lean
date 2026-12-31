module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Meter
public import OAI.NumberTheory.Langlands.Plaques.Part
public import OAI.NumberTheory.Langlands.LatticeModifications.Roster

/-!
# Finite reading of an offer

The coin-sector prescription evaluated on any step weight,
with finite-request meaning. Linear map to meter price germs;
buffer estimate from any one order prescription.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Topology.Langlands


open Plaques

lemma AfterFine.step {R : Roster} {D : Setting R} {P}
    (e : AfterFine D P) (q : D.plaques.simple → Prop)
    (z : q 0)
    (a : ∀ x y, q x → q y → q (x+y)) (m : ∀ (c : ℂ) x, q x → q (c • x))
    (t : ∀ ⦃V⦄, IsCO V → ∀ ⦃b⦄, P V b →
      ∀ (h : b ∈ D.plaques.small), q (D.plaques.bit h)) (x) : q x := by
  refine D.plaques.token_test q z a m (fun s hs => ?_) x
  obtain ⟨V,O,l,c,k,g⟩ := e.select hs
  exact ⟨V,O,l,k,fun _ h => t c (g _ h) h.small⟩

namespace Ordnance.Offer

open Lab Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}

def pad (w : A.Offer σ) (s : b.Spot) (c : Set A.D.D) :=
  ∑ δ ∈ w.sectors, (w.leaf δ c).report s

variable {w : A.Offer σ}

lemma pad_germ (b : A.ChartBook σ) (w : A.Offer σ) (c : Set A.D.D) :
    ((fun s : b.Spot => w.pad s c) : b.Prices) =
      ∑ δ ∈ w.sectors, (w.leaf δ c).ask b := by
  let f (δ) : b.Spot → ℂ := (w.leaf δ c).report
  rw [show (fun s => w.pad s c) = ∑ δ ∈ w.sectors, f δ by
      funext; rw [Finset.sum_apply]; rfl]
  exact map_sum (Germ.coeAddHom b.season) f _

namespace Valid

variable (v : w.Valid b) (g : b.Scaffold)
include v g

lemma ask_union {a c} (ha : A.D.plaques.Coin w.U w.O a)
    (hc : A.D.plaques.Coin w.U w.O c) (hu : A.D.plaques.Coin w.U w.O (a ∪ c))
    (h : Disjoint a c) (δ) :
    (w.leaf δ (a ∪ c)).ask b = (w.leaf δ a).ask b + (w.leaf δ c).ask b := by
  rw [(v.union δ h ha hc hu).ask g (v.unique _ hu) (v.unique _ ha) (v.unique _ hc),one_smul]

lemma part_add :
    A.D.plaques.PartAdd w.U w.O b.season w.pad := by
  intro a c ha hc hu h
  have e :
      ((fun s : b.Spot => w.pad s (a ∪ c)) : b.Prices) =
        ((fun s : b.Spot => w.pad s a) : b.Prices) +
          ((fun s : b.Spot => w.pad s c) : b.Prices) := by
    simp only [pad_germ,v.ask_union g ha hc hu h, Finset.sum_add_distrib]
  exact Germ.coe_eq.mp
    (show _ = ((fun s : b.Spot => w.pad s a + w.pad s c) : b.Prices) from e)

lemma spread {c} (hc : A.D.plaques.Coin w.U w.O c) {s} (hs : w.sectors ⊆ s) :
    ((fun p : b.Spot => w.pad p c) : b.Prices) =
      ∑ δ ∈ s, (w.leaf δ c).ask b := by
  rw [pad_germ]
  apply Finset.sum_subset hs
  intro δ _ h
  rw [v.blank h hc]
  have e := v.ask_union g hc (coin_empty ..) (by simpa) (by simp) δ
  simpa using e.symm

lemma part_bound {t r}
    (cheap : w.q.dir.Cheap w.script t r (w.q.dir.old.vec 1)) :
    A.D.plaques.PartBound w.U w.O b.season
      (fun s N => ∃ C, s.meter.Cap t r C ∧ N = w.sectors.card * C)
      w.pad := by
  intro c hc
  have e : ∀ᶠ s in b.season, ∀ δ ∈ w.sectors, Nonempty ((w.leaf δ c).Home b s.active) :=
    (eventually_all_finset ..).mpr fun δ _ =>
      (ChartBook.high.eventually (v.docks g δ hc)).mono fun s i => i s.active
  filter_upwards [e] with s i
  rintro _ ⟨C,h,rfl⟩
  simpa [pad] using
    (norm_sum_le_of_le _ (fun δ hδ => Leaf.report_le (v.unique δ hc) cheap s (i δ hδ).some h))

end Valid

abbrev Ticket (b : A.ChartBook σ) := A.D.plaques.simple →ₗ[ℂ] b.Prices

def Prints (w : A.Offer σ) (b : A.ChartBook σ) (L : Ticket b) :=
  PartReceipt w.U w.O R.Haar w.pad L

open Classical in
def fare (w : A.Offer σ) (b : A.ChartBook σ) : Ticket b :=
  epsilon (w.Prints b)

variable (h : AfterFine A.D w.CanTest) {L : Ticket b}

lemma Prints.slot (p : w.Prints b L) {V} (co : IsCO V) {c} (hc : w.CanTest V c) :
    L (A.D.plaques.bit hc.2.small) =
      (↑(R.Haar.real V) : ℂ) • ((fun s : b.Spot => w.pad s (flood w.U c)) : b.Prices) :=
  p V co hc.1 c hc.2

include h

lemma Prints.fare_eq (p : w.Prints b L) : w.fare b = L := by
  have u : w.Prints b (w.fare b) := Classical.epsilon_spec ⟨_,p⟩
  exact LinearMap.ext (h.step (fun x => w.fare b x = L x) (by simp)
    (by intros x y hx hy; rw [map_add,map_add,hx,hy])
    (by intros c x hx; rw [map_smul,map_smul,hx])
    (fun _ co _ hc _ => (u.slot co hc).trans (p.slot co hc).symm))

lemma stretch : A.D.plaques.Stretch w.U w.O :=
  fun _ z a m t => h.step _ z a m fun _ co _ hc _ => t _ co hc.1 _ hc.2

namespace Valid
variable (v : w.Valid b) (g : b.Scaffold)
include v g

lemma prints : w.Prints b (w.fare b) := by
  have := h.valid
  obtain ⟨_,-,u⟩ := part_receipt b.season R.Haar v.co v.patrol v.coloring (stretch h)
  obtain ⟨L,p,-⟩ := u _ (v.part_add g)
  exact Classical.epsilon_spec ⟨L,p⟩

lemma fare_bit {V} (co : IsCO V) {c} (hc : w.CanTest V c) {s} (hs : w.sectors ⊆ s) :
    w.fare b (A.D.plaques.bit hc.2.small) =
      (↑(R.Haar.real V) : ℂ) • (∑ δ ∈ s, (w.test δ c).ask b) := by
  rw [(v.prints h g).slot co hc, v.spread g (hc.2.pay v.patrol v.co hc.1) hs]; rfl

/-- Uniform finite-request bound. Price tag, ratio and geometric
constant depend on the offer, not the weights or rig. -/
lemma buffer {j} (issued : w.Issued j) :
    ∃ (t : RateTag) (r K : ℝ), t.j = j ∧ 0 < r ∧ 0 ≤ K ∧
      Buffer (fun s => s.meter.Cap t r) K (w.fare b) := by
  have := h.valid
  obtain ⟨t,r,jt,cheap⟩ := issued 1 (orthant_pos.mpr fun _ => zero_lt_one)
  obtain ⟨K,k,u⟩ := part_receipt b.season R.Haar v.co v.patrol v.coloring (stretch h)
  obtain ⟨L,p,bd⟩ := u _ (v.part_add g)
  refine ⟨t,r,K*w.sectors.card,jt,cheap.pos,by positivity,?_⟩
  rw [Prints.fare_eq h p]
  intro s hs e
  filter_upwards [bd _ (v.part_bound g cheap) s hs e] with i hi
  obtain ⟨f,n,c⟩ := hi
  exact ⟨f,fun _ m => by rw [mul_assoc]; exact n _ ⟨_,m,rfl⟩,c⟩

end Valid
end Ordnance.Offer
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
