module

public import OAI.NumberTheory.Langlands.LatticeModifications.Offers
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Flit
public import OAI.NumberTheory.Langlands.LatticeModifications.AnchorStage
public import OAI.NumberTheory.Langlands.LatticeModifications.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Theme.Select
import OAI.NumberTheory.Langlands.LatticeModifications.Packet

/-!
# Slot representatives for point and ordinary readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Anchor Filter _root_.Topology
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p} {E : Type*}

def pages (r : Station I l y) (A : Badges) (μ : E → f.Single) :
    Notebook (fun e => (μ e).C) (r.poses A) where
  mass i := (⊤ : Reserve).mass A (r.micro i) * (r.s i).weight A
  unit i := (⊤ : Reserve).unit A (f.gears S.chassis) (r.s i) r.x (r.micro i)
  mass_pos i := by positivity
  unit_pos i := by positivity
  bundle i e := r.bundle (μ e).D ⊤ A i
  cut i e := r.cut (μ e).D ⊤ A i

def loose (r : Station I l y) (A : Badges) : Ticket (r.poses A) :=
  fun n => {x | r.Allows A n x.1 x.2}

def stage (S : FieldSetup F) (v : I → f.Single) :
    Stage R p I where
  C i := (v i).C
  D i := (v i).D
  gears := f.gears S.chassis

/-- Representatives for one slot. -/
structure Album (r : Station I l y) (A : Badges) (μ : E → f.Single) (k : ℕ) where
  book : (pages r A μ).Pages
  jet (x : Fleck r.v k) (q : ℝ) : (pages r A μ).Pages
  le (x q i e) : jet x q i e ≤ book i e

variable {r : Station I l y} {A : Badges} {μ : E → f.Single} {k : ℕ}

namespace Album

open Topology.Langlands

structure Keeps (H : Album r A μ k)
    (U : UFrame I) (t : Ticket (r.poses A)) (wage : ℝ)
    (x : l.RootDay (y k)) (w : S.clock.Panel → ℝ) (j : ℝ) : Prop where
  ordinary : (pages r A μ).Occupied (U := U) (fun _ => t) H.book wage
  wins : (pages r A μ).Wins U t wage
  packed : (pages r A μ).Packed U (loose r A) H.book
  mark : ∀ a : Fleck r.v k, a.FirstLight U x → a.blot.w = w →
    ∀ q ∈ Set.Ioo 0 j, ∀ m, Follows U.f a.blot.mask m →
      (pages r A μ).Occupied (U := U) (flit r A a q m)
        (H.jet a q) ((point r A a).r q)
  moored : ∀ a : Fleck r.v k, a.FirstLight U x → a.blot.w = w →
    ∀ q ∈ Set.Ioo 0 j, ∀ m, Follows U.f a.blot.mask m →
      ∀ g : Gauge U, ∃ n, ∀ᶠ i in U.f, ∀ P n',
        ⟨i,P⟩ ∈ flit r A a q m g n' → r.Quay A n i P

def Permitted [Serre.Available.{0}] (H : Album r A μ k)
    (U : UFrame I) (x : l.RootDay (y k)) (w : S.clock.Panel → ℝ) (j : ℝ) : Prop :=
  ∀ a : Fleck r.v k, a.FirstLight U x → a.blot.w = w →
    ∀ e : I → E,
      ((stage S (μ ∘ e)).lease r A a).Offers U j (fun q i => H.jet a q i (e i))

variable {t : Ticket (r.poses A)} {wage : ℝ}
  {x : l.RootDay (y k)} {w : S.clock.Panel → ℝ} {j : ℝ}

omit [GenericKit] in
private lemma bounded (slots : A.slots = {k}) (native : S.clock.Native p ((y k).order false) w)
    (a : Fleck r.v k) (h : a.FirstLight U x) (e : a.blot.w = w) :
    (point r A a).Bound U (loose r A) := by
  subst w
  obtain ⟨δ, pos, ok⟩ := h.near
  obtain ⟨n, hn⟩ := a.blot.spot_tier x native
  refine ⟨n, ?_⟩
  filter_upwards [ok] with i hi d hd z hz
  obtain ⟨c,hc,near⟩ := hi
  refine ⟨?_, hz.2⟩
  rintro ⟨k',hk'⟩
  have q : k' = k := by simpa [slots] using hk'
  subst k'
  apply hn _ pos hd _ near
  rw [← a.zone_of hc]
  obtain ⟨_,h⟩ := hz.1
  exact h

structure CanPrint [Serre.Available.{0}] (r : Station I l y) (A : Badges) (μ : E → f.Single) (k : ℕ) (U : UFrame I)
    (t : Ticket (r.poses A)) (wage : ℝ) (x : l.RootDay (y k))
    (w : S.clock.Panel → ℝ) (j : ℝ) : Prop where
  thin : ∀ n, t n ⊆ loose r A n
  slots : A.slots = {k}
  ordinary : (y k).Ordinary
  native : S.clock.Native p ((y k).order false) w
  co : IsCO (l.dayK x)
  tight : ∀ e, ∃ L, (pages r A μ).Tight U (loose r A) wage e L
  wins : (pages r A μ).Wins U t wage
  clear : ∀ a : Fleck r.v k, a.FirstLight U x → a.blot.w = w →
    (point r A a).Cleared (pages r A μ) U j
  audible : ∀ a : Fleck r.v k, a.FirstLight U x → a.blot.w = w →
    ∀ q ∈ Set.Ioo 0 j, (point r A a).Audible (pages r A μ) U q

variable [HaveLocale] [Serre.Available.{0}] [Nonempty E] [U.CI]

lemma CanPrint.issue (h : CanPrint r A μ k U t wage x w j) :
    ∃ H : Album r A μ k, H.Keeps U t wage x w j ∧ H.Permitted U x w j := by
  obtain ⟨L, packed, ord⟩ := Notebook.exists_binder h.thin h.tight h.wins
  have mk (a : Fleck r.v k) (q : ℝ) :
      ∃ J, (∀ i e, J i e ≤ L i e) ∧
        (a.FirstLight U x → a.blot.w = w → q ∈ Set.Ioo 0 j →
          (point r A a).Cert (pages r A μ) U q J) := by
    by_cases ok : a.FirstLight U x ∧ a.blot.w = w ∧ q ∈ Set.Ioo 0 j
    · obtain ⟨aa,eq,hq⟩ := ok
      obtain ⟨J,hj,le⟩ := (h.clear a aa eq).mark hq (bounded h.slots h.native a aa eq) packed
      exact ⟨J,le,fun _ _ _ => hj⟩
    · exact ⟨L,fun _ _ => le_rfl, fun aa eq hq => False.elim (ok ⟨aa,eq,hq⟩)⟩

  choose J le cert using mk
  refine ⟨⟨L,J,le⟩, ⟨ord,h.wins,packed,?_,?_⟩, ?_⟩
  · intro a aa eq q hq m hm
    refine Flit.occupies hm aa h.co hq.1 ?_ (cert a q aa eq hq)
    intro b ab ew
    exact (h.clear b ab (ew.trans eq)).profile hq (h.audible b ab (ew.trans eq) q hq)
  · intro a aa eq q hq m hm
    exact Flit.moored aa h.co h.ordinary (eq ▸ h.native) h.slots hm hq.1
  · intro a aa eq e
    obtain ⟨v,s⟩ := h.clear a aa eq e
    exact ⟨v,s,fun {q} hq => cert a q aa eq hq e⟩

end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Stack
