module

public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceMorning
public import OAI.NumberTheory.Langlands.LatticeModifications.Spark.ProvinceResults
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel.CartRevenue

/-!
# Freight

Wrap the station capsules at actual terrain as satchels.
Shipment crates are Register crates. On an eligible epoch
the qualifying satchels meet the peak condition; we isolate
the Solvent criterion as a scalar lower bound on their prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Epic Custodian Mirror
open scoped Ac _root_.Topology

namespace Epic.Crate

lemma Special.congr_ker {I : Type} {U : UFrame I} {g : I → Gear}
    {M : Type*} {B : ∀ i, (g i).N} {p : Crate U g M B}
    {K J} {r} (h : p.Special K r) (e : ∀ᶠ i in U.f, K i = J i) :
    p.Special J r where
  healthy := h.healthy
  ker_pays hr := (h.ker_pays hr).mono (e.mono fun _ h => h.ge)
  slice_full ht := (h.slice_full ht).congr_plate
    (e.mono fun _ h => congrArg (· ⊔ _) h.symm)
  value := h.value

end Epic.Crate

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {D : ∀ i, Vox R p (C i)} {z : I → Badge → ℕ} {g : I → Gear}
  {b : ∀ i, Book (g i).N Badge}
  (k : ∀ i, Spark S (D i) (z i) (g i) (b i))
  (U : UFrame I) (T : I → Terrain l y) (t : Terrain l y)
  (q : Fuel) (A : Badges) {M : Type*} (site : ∀ i, (T i).poses A → M)

def Station.tote (r : Station I l y)
    (D : ∀ i, Vox R p (C i)) (q : Gears) (A : Badges) (site : ∀ i, r.poses A i → M) :
    Satchel C where
  sites := r.poses A
  S := M
  c := r.capsule D q ⊤ A
  s := r.store A site

namespace Spark

open CategoryTheory.Langlands

abbrev freight : Satchel C := -- ensure args k explicit to infer
  let _ := k
  (Terrain.land T t z).tote D q.gears A site

abbrev manifest : Shipment g (fun i => (k i).amb.v A) (freight k T t q A site).c :=
  ship k T t q A

lemma ship_eq_reg :
    (manifest k T t q A site).crate (freight k T t q A site).s U =
      (reg k U T q A site).crate :=
  ship_crate ..

lemma ship_eq_ker (h : ∀ᶠ i in U.f, (k i).Good q A) :
    ∀ᶠ i in U.f,
      (reg k U T q A site).ker i =
        (manifest k T t q A site).ker (fun j => (k j).seed A) i :=
  h.mono fun _ hi => hi.ker A le_rfl

variable {k U T t q A}

lemma Paid.peak (h : Paid k U T t q A) :
    Shipment.Peak U (freight k T t q A site).c (freight k T t q A site).s
      (fun i => (k i).seed A) (t.sched.harvest A) where
  vol := by
    simp only [freight, Station.tote, Terrain.cap_unit]
    exact h.vol
  catches n ε he := by
    filter_upwards [h.catches n ε he] with i hi v hv
    simp only [freight, Station.tote, Terrain.cap_mass]
    exact hi v ((t.land_allows ..).mp hv.1)

lemma Paid.healthy [U.CI] (h : Paid k U T t q A)
    (l : Shipment.Legit U (freight k T t q A site).c (freight k T t q A site).s) :
    (reg k U T q A site).crate.Healthy := by
  rw [← ship_eq_reg _ _ _ t]
  exact Shipment.healthy _ _ l (h.peak site)

lemma Paid.fiscal [U.CI] (h : Paid k U T t q A)
    (l : Shipment.Legit U (freight k T t q A site).c (freight k T t q A site).s)
    (good : ∀ᶠ i in U.f, (k i).Good q A)
    (rich : ∀ d, (reg k U T q A site).crate.Deep d →
      d * t.sched.harvest A ≤ (reg k U T q A site).crate.value (fun _ => d)) :
    (reg k U T q A site).Fiscal (t.sched.harvest A) where
  epi := by
    filter_upwards [good] with i hi
    change ((g i).c.ev.map ((k i).send A)).Epic
    obtain ⟨f,hf⟩ := hi.epi A le_rfl
    intro y
    refine ⟨((g i).c.ev.map f) y, ?_⟩
    rw [← Mor.seq_apply, ← AF.map_seq, hf, AF.map_aid]
    simp
  special := by
    rw [← ship_eq_reg _ _ _ t] at rich ⊢
    exact (Shipment.special _ _ l (h.peak site) rich).congr_ker
      ((ship_eq_ker k U T t q A site good).mono fun _ => Eq.symm)

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {H : Fleet R p} {f : Supply.Face} {mask : Badges}

lemma Morning.funded
    (h : Morning k U H f T t mask) (s : Solvent k U T t (H.ore S) mask)
    (e : A ⊆ mask) (a : A.Nonempty) :
    (freight k T t (H.ore S) A site).Funded U (manifest k T t (H.ore S) A site)
      (t.sched.harvest A) := by
  refine ⟨_,(h.paid A e a).peak site,?_⟩
  rw [ship_eq_reg]
  exact (s.reg_fiscal e a site).special.congr_ker
    (ship_eq_ker k U T t _ A site (h.mono e).good)
end Spark
end OAI.NumberTheory.Langlands.LatticeModifications
