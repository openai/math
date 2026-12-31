module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Cleared
public import OAI.NumberTheory.Langlands.LatticeModifications.Mid.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Mid.Reference
public import OAI.NumberTheory.Langlands.LatticeModifications.AnchorStage
public import OAI.NumberTheory.Langlands.LatticeModifications.Cased

/-!
# Clearing station leases with scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mid

open Stack Filter _root_.Topology
open scoped Ac

variable {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {r : Station I l y} {A : Badges}

variable [GenericKit.{0}]
  {j : ℕ} (f : Fleck r.v j) (pos : ∀ i, 0 < f.blot.w i)

def zone (A : Badges) (pos : ∀ i, 0 < f.blot.w i) : Zone (r.poses A) where
  area := r.spot A f
  ρ := f.blot.rent
  cont := f.blot.rent_continuous
  mono := fun _ hx _ _ le => f.blot.rent_mono pos hx le

variable (g : Anchor.Stage R p I)

def sale (v : g.Valid r U A) : Auction g.C U (zone (r := r) f A pos) where
  c := g.cap r A
  valid := v
  s := r.s0.sigma A
  pos := r.s0.sigma_pos _

def silent (v : g.Valid (mute r) U A) : Auction g.C U (zone (r := r) f A pos) :=
  sale (r := mute r) f pos g v

def Shelter (r : Station I l y) (A : Badges) (U : UFrame I) : Prop :=
  ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f,
    ∃ c : Canopy ((g.cap (mute r) A).bundle i) ((g.cap r A).bundle i),
      c.SetUp ((r.s i).weight A) ∧ ∀ z, r.Allows A n i z →
        c.Shelter ((g.cap (mute r) A).cut i z) ((g.cap r A).cut i z) (ε * (g.cap r A).mass i)

variable (m : g.Valid (mute r) U A) (v : g.Valid r U A)
  [∀ i, Subsingleton (Eval (g.C i))]

omit [∀ i, Subsingleton (Eval (g.C i))] in
lemma relay (h : r.Valid U A) (sh : Shelter g r A U) (slots : A.slots = {j})
    (case' : f.Cased U) :
    Relay (silent f pos g m) (sale f pos g v) (fun i => (r.s i).weight A) where
  pos _ := Schedule.weight_pos ..
  mass i := by
    simp [silent, sale, Anchor.Stage.cap, Station.capsule, mute, mute_weight]
  ratio := by
    have t := (tending h).div_const (r.s0.sigma A)
    rw [div_self (r.s0.sigma_pos _).ne'] at t
    refine t.congr' (Eventually.of_forall fun i => ?_)
    simp only [silent, sale, Anchor.Stage.cap, Station.capsule,
      Auction.basis, mute, Reserve.top_unit, mute_sigma, one_mul]
    rw [reprice (r.s i), Schedule.sigma]
    field_simp
  covers ε hp := by
    obtain ⟨n, hn⟩ := r.allows_spot case' slots
    filter_upwards [sh n ε hp, hn] with i hi ti
    obtain ⟨c,k,e⟩ := hi
    exact ⟨c,k,fun _ ht x hx => e _ (ti _ (hp.trans_le ht) x hx)⟩

include pos in
theorem market [Serre.Available.{0}] [U.CI] (h : r.Valid U A)
    (sh : Shelter g r A U) (slots : A.slots = {j}) (case' : f.Cased U)
    {w : ℝ} (settled : (g.lease (mute r) A f).Cleared m w) :
    (g.lease r A f).Cleared v w := by
  let b := sale f pos g v
  have c : b.Clears w := (relay f pos g m v h sh slots case').clear
    (Auction.clears (fun x hx _ => settled.paid x hx one_pos) fun _ hx => settled.witness hx)
  exact ⟨b.cont,b.mono,fun x hx _ => c.paid x hx,c.witness⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mid
