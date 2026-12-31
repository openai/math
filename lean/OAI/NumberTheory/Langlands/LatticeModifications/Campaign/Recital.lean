module

public import OAI.NumberTheory.Langlands.LatticeModifications.Harvest.Score.Elocution
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxTent
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Warrant

/-!
# Pack at joint prices via common sale

Recital criterion: formulate using a score at rectangular stands
and a payment condition on stickers, for an arbitrary landing (to
allow the joint mask support). Then specialize to statutory fees
for ordinary landing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

universe v w x
open Filter _root_.Topology Set Sampling Wall AG

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type} {U : UFrame I}
  {Q : Shape (l.roster B)}
  (r : Station I l y) (v : Viewport U) {Z : Finset ℕ}
  (w : Watcher r.v Q) (hv : w.view.Views Z)
  (M : Layout l y Z)
  {N : Type w} {K : Type x} {A : K → Type v}
  [∀ k, Lattice (A k)] [∀ k, Ranked (A k)]
  [∀ k, Lowers (A k)] [∀ k, OrderBot (A k)]
  (q : Harvest.Score r.v Z N K A)
  (a : K → Badges) (ha : ∀ k, (a k).slots = Z)
  (P : ∀ k, Surface (U.Sky (r.poses (a k))) (A k))


variable (U) in
/-- A site may be invoiced if band-approved at any tent-permitted
stand sharing the layout cone with universal staffing. -/
def Invoiceable (tent : BoxTent S) (cap : ℕ → ℝ) (m : N) : Prop :=
  ∀ n b, tent.Permit U r.v0.tariff cap (fun _ => n) b →
    b.cone = M.cone →
    (∀ a, r.Valid U a → a.slots = Z → b.Staffed r a U) →
    q.band n b m

structure StageReady (C : Scene Q l.field) : Prop where
  lim : Venue.Limit U Z r.v r.v0
  legal : ∀ j ∈ Z, (r.v0.quake j).Legal
  sees : w.view.Sees r.v0 C
  active : M.Active r.v0.tariff U r.v
  asks : ∀ k b R t, q.D k b R t = b.ask r (a k) v (P k) ((R*t) • 1)


section Joint
variable {C : Scene Q l.field} {J D : Type}
  [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] [SMul J C.Strings]
  {G : Plaques J D}

/-- Joint sale. `h g` are stickers in viewport width units. -/
structure Recital (L : Landing l B D) (h g : K → Sticker G C.Strings) : Prop where
  stage : StageReady r v w M q a P C
  one (x : C.Strings) : (1 : J) • x = x
  finance k : Treasurer r (a k) v (P k)
  thick : ∃ δ > 0, ∀ᶠ i in U.f, δ ≤ v.width i
  backed k :
    let T := w.roll r (a k) (ha k ▸ hv) C L .ord
    (P k).Rich (T.country U) ∧
    T.Strikes (P k) (q.hi k) (h k).atD ∧ T.Strikes (P k) (q.dust k) (g k).atD ∧
    q.hi k ≤ T.bid (P k) (h k).atD ⊔ q.dust k
  regular k :
    Tendsto (fun ε => gap (q.hi k) (lower ε (q.hi k))) (𝓝[>] 0) (𝓝 0)
  capped k : Capped (h k).atD
  lc (k x) : IsLocallyConstant fun z => h k z x
  comparator (k x) : IsLocallyConstant fun z => g k z x
  plateau k : ∃ c, (h k).Plateau C.ball c
  ap k : 0 ≤ q.ap k

  supply (δ : ℝ) (dp : 0 < δ) :
    ∃ T : Booth G C.Strings, T.ball = C.ball ∧
      ∃ wt V, L.Tame wt ∧ T.OpenForSale V wt Q.dim (q.budget + δ) ∧
      ∀ k, (w.wharf r (a k) hv (ha k) C L .ord M v (P k)).TollLaw
        (L.port T V) (h k).atD (g k).atD (q.ap k + δ)
  invoice :
    ∃ tent cap, ∀ z ∈ L.support, ∀ x,
      (∃ k, max ((g k).atD z x) 0 < (h k).atD z x) →
      ∃ m, Invoiceable U r M q tent cap m ∧
        ∀ k, q.H + q.fee k m ≤ max ((h k).atD z x) 0 ∧
          (max ((g k).atD z x) 0 < (h k).atD z x → q.H + q.fee k m = (h k).atD z x)

end Joint


section Ordinary

variable {C : Scene Q l.field} {O : Layer Q} {F₀ : Farm O}

/-- Recital on a wall geometry, assuming the stickers can be invoiced
at actual poses. -/
structure Gala (s : Statute F₀ C) (J : EPicR F₀.special.gd)
    (L : K → EPicR F₀.special.gd) (d e : K → VDivR F₀.param) : Prop where
  stage : StageReady r v w M q a P C
  unit : Tendsto v.width U.f (𝓝 1)
  proper : s.Proper
  warrant k : s.Warrant r (a k) v (P k) w (ha k ▸ hv) (L k)
  budget : s.gross J ≤ q.budget
  weak : J ∈ F₀.special.gd.weak
  ap k : 0 < q.ap k
  covers k : q.ap k • J - (L k - F₀.cl (d k)) ∈ F₀.special.gd.weak
  pair k :
    let t := (s.ward r U (a k) w (ha k ▸ hv) (L k)).tab (P k) (r.Home U (a k))
    q.hi k = t (d k) ∧ q.dust k = t (e k)
  invoice :
    ∃ tent cap, ∀ᶠ i in U.f, ∀ x, ∃ m, Invoiceable U r M q tent cap m ∧
      ∀ k, q.H + q.fee k m = s.raw w hv (d k) i x

end Ordinary


/-- Score-service criteria, no additional station hypotheses. -/
structure House : Prop where
  recital {C : Scene Q l.field} {J D : Type}
      [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] [SMul J C.Strings]
      {G : Plaques J D} {L : Landing l B D} {h g : K → Sticker G C.Strings} :
    Recital r v w hv M q a ha P L h g → q.Served
  gala {C : Scene Q l.field} {O : Layer Q} {F₀ : Farm O} {s : Statute F₀ C} {J L d e} :
    Gala r v w hv M q a ha P s J L d e → q.Served

class RecitalLaw : Prop where
  house {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
    {I : Type} {U : UFrame I}
    {Q : Shape (l.roster B)}
    (r : Station I l y) (v : Viewport U) {Z : Finset ℕ}
    (w : Watcher r.v Q) (hv : w.view.Views Z)
    (M : Layout l y Z)
    {N : Type w} {K : Type x} {A : K → Type v}
    [∀ k, Lattice (A k)] [∀ k, Ranked (A k)]
    [∀ k, Lowers (A k)] [∀ k, OrderBot (A k)]
    (q : Harvest.Score r.v Z N K A)
    (a : K → Badges) (ha : ∀ k, (a k).slots = Z)
    (P : ∀ k, Surface (U.Sky (r.poses (a k))) (A k)) [Finite K] :
    House r v w hv M q a ha P


section
variable {r v w hv M q a ha P} [Finite K] [RecitalLaw.{v,w,x}]

lemma Recital.served {C : Scene Q l.field} {J D : Type}
    [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] [SMul J C.Strings]
    {G : Plaques J D} {L : Landing l B D} {h g : K → Sticker G C.Strings}
    (ok : Recital r v w hv M q a ha P L h g) :
    q.Served :=
  (RecitalLaw.house ..).recital ok

lemma Gala.served {C : Scene Q l.field} {O : Layer Q} {F₀ : Farm O}
    {s : Statute F₀ C} {J L d e}
    (ok : Gala r v w hv M q a ha P s J L d e) :
    q.Served :=
  (RecitalLaw.house ..).gala ok

end

/-- Layout existence. See also `Layout.goodCone`. -/
lemma HaveLayout.arrange [HaveLayout] (r : Station I l y) (U : UFrame I) (Z : Finset ℕ)
    (legal : ∀ j ∈ Z, (r.v0.quake j).Legal)
    (lim : Venue.Limit U Z r.v r.v0) :
    ∃ M : Layout l y Z, M.Active r.v0.tariff U r.v :=
  (HaveLayout.make Z _ _ legal).imp fun _ h => h.active lim

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
