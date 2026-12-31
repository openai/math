module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Episode
public import OAI.NumberTheory.Langlands.UFrame.Epoch
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Fiscal
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Balance
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Wires
import OAI.NumberTheory.Langlands.UFrame.EpochBind

/-!
# Funding an annual move at an intermediate epoch

Membership in a horizontal supply is declared using *full* coupons at
an epoch attached to the sub-inventory on which a move is given. This is
to facilitate transporting such membership to larger inventories.

For the economic testing in a larger inventory only *clearance* is
required (in each era), so changes of epoch to earlier ones are harmless
when testing. The main point below is the corresponding roll lemma on
trims for moves.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open Custodian Epic Mirror Filter
open Pillar (Orchard)
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {g : I → Gear} {X : Wire g}

/-- The move is vouched for at this frame by a full trim (with battery
`F`). No orchard needed. -/
def Funded {S : Type*} (p : Register U g S X) (L : Shelves g)
    (a : S → ℝ) (F : Wire g) (x : Move X) : Prop :=
  ∃ T, (∀ᶠ i in U.f, Tenant (L i) (F i) (T i) (x i)) ∧ (p.wr F).Full a T

lemma Funded.congr {S : Type*} {p : Register U g S X} {L : Shelves g}
    {a F} {x y : Move X} (h : Funded p L a F x)
    (e : ∀ᶠ i in U.f, x i = y i) : Funded p L a F y := by
  obtain ⟨T, h, hh⟩ := h

  refine ⟨T, ?_, hh⟩
  filter_upwards [h, e] with _ h e
  rwa [← e]

/-- The same quote data at any other frame. -/
def issue {S : Type*} (p : Register U g S X) (V : UFrame I) :
    Register V g S X :=
  ⟨p.acct⟩

variable {σ : Type} {O : Orchard σ} {p : Register U g O.S X} {L : Shelves g}
variable {a : O.Fee} {w : σ → ℝ} {F : Wire g}

-- Reduction to Epic.Crate.Fiscal: the roll of clearances needs no leak.
private def stripped (O : Orchard σ) : Orchard σ :=
  { O with leak := fun _ _ _ _ => False }

private lemma stripped_sound (h : O.Sound) : (stripped O).Sound :=
  { h with
    carry := fun {_} hx {_} ha y => (h.carry hx ha y).mono fun _ ⟨b,hb,e⟩ =>
      ⟨b,⟨hb.1,hb.2⟩,e⟩ }

private lemma fiscal (h : p.Promising O L w) :
    p.crate.Fiscal (stripped O) w where
  healthy := h.fiscal.special.healthy
  wide := h.wide
  pay := h.pay
  leak _ _ e := e.elim

private lemma fiscal_wr (h : p.Promising O L w) (hf : Light U F) :
    (p.wr F).crate.Fiscal (stripped O) w where
  healthy := (fiscal h).healthy.wr hf
  wide := h.wide
  pay h1 h2 := ((fiscal h).healthy.value_wr hf h1).trans (h.pay h1 h2)
  leak _ _ e := e.elim


lemma roll (hel : O.Sound) (D : U.Epoch)
    (h : p.Promising O L w) {w' : I → σ → ℝ}
    (h' : ∀ᶠ i in U.f, (issue p (D.inn i)).Promising O L (w' i))
    (hw : Tendsto w' U.f (𝓝 w)) {T : Plate g X}
    (ht : ∀ᶠ i in U.f, (issue p (D.inn i)).Full a T) :
    p.Cleared (O.hot w) a T := by
  exact (fiscal h).mov_cleared D (stripped_sound hel)
    (h'.mono (fun _ => fiscal)) hw (ht.mono (fun _ => Crate.Full.cleared))

/-- Gluing existential witnesses on dependent sequences. -/
theorem paste {I : Type*} {U : UFrame I} (D : U.Epoch) {X : I → Type*}
    (P : UFrame I → (∀ i, X i) → Prop)
    (hc : ∀ V s t, P V s → (∀ᶠ j in V.f, s j = t j) → P V t)
    (h : ∀ᶠ i in U.f, ∃ s, P (D.inn i) s) :
    ∃ t, ∀ᶠ i in U.f, P (D.inn i) t := by
  obtain ⟨_, s, _⟩ := h.exists
  have : Nonempty (∀ i, X i) := ⟨s⟩
  let q V := Classical.epsilon (P V)
  refine ⟨(fun j => q (D.inn j) j), ?_⟩
  filter_upwards [D.fixed, h] with i hd hi
  refine hc _ (q _) _ (Classical.epsilon_spec hi) ?_
  exact hd.mono fun j hj => congrFun (congrArg q hj.symm) j


lemma full_congr {S : Type*} {p : Register U g S X} {a} {s t : Plate g X}
    (hs : p.Full a s) (he : ∀ᶠ i in U.f, s i = t i) : p.Full a t :=
  Crate.Full.congr_plate hs (he.mono fun i e => congrArg ((p.acct i).pre) e.symm)

/-- Authorize a movement earned at a later epoch. -/
theorem roll_funded (hel : O.Sound) (D : U.Epoch)
    (h : p.Promising O L w) {w' : I → σ → ℝ}
    (h' : ∀ᶠ i in U.f, (issue p (D.inn i)).Promising O L (w' i))
    (hw : Tendsto w' U.f (𝓝 w)) {x : Move X}
    (ht : ∀ᶠ i in U.f, Funded (issue p (D.inn i)) L a F x) :
    p.Authorized O L w a x := by
  let P V (T : Plate g (pair X F)) :=
    (∀ᶠ i in V.f, Tenant (L i) (F i) (T i) (x i)) ∧ ((issue p V).wr F).Full a T
  obtain ⟨T, ht⟩ := paste D P (fun V s t h he =>
    ⟨(h.1.and he).mono fun _ e => e.2 ▸ e.1, full_congr h.2 he⟩) ht
  have hTenant := D.eventually_iff.mpr (ht.mono fun _ h => h.1)
  refine ⟨F,T,hTenant,?_⟩
  exact (fiscal_wr h (hTenant.mono fun _ h => h.rank)).mov_cleared D
    (stripped_sound hel)
    ((h'.and ht).mono fun _ e => fiscal_wr e.1 (e.2.1.mono fun _ h => h.rank))
    hw (ht.mono fun _ e => Crate.Full.cleared e.2)


/-- Refinement idiom: if a property on frames survives rolling from
a subordinate family, it survives coarsening epochs. -/
lemma nested {I : Type*} {U : UFrame I} {D E : U.Epoch} (h : D ≤ E) :
    ∀ᶠ i in U.f, ∃ d : (D.inn i).Epoch, d.inn = E.inn := by
  filter_upwards [UFrame.Epoch.refine h, D.eventually_iff.mp E.fixed] with _ r s
  exact ⟨⟨_,fun {P} => r P,s⟩,rfl⟩

lemma limits {I : Type*} {U : UFrame I} (D : U.Epoch)
    {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {f f' : I → X} {x : X} (h : Tendsto f U.f (𝓝 x))
    (h' : ∀ᶠ i in U.f, Tendsto f (D.inn i).f (𝓝 (f' i))) :
    Tendsto f' U.f (𝓝 x) := by
  apply (closed_nhds_basis x).tendsto_right_iff.mpr
  intro s hs
  filter_upwards [h', D.eventually_iff.mp (h.eventually hs.1)] with _ hi hh
  exact hs.2.mem_of_tendsto hi hh

end OAI.NumberTheory.Langlands.LatticeModifications.Author

