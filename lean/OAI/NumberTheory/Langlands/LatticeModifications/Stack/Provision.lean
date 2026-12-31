module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Canopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Compose
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Winnings
public import OAI.NumberTheory.Langlands.LatticeModifications.PostageX
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesRadio
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
import OAI.NumberTheory.Langlands.LatticeModifications.Mid.Market
import OAI.NumberTheory.Langlands.LatticeModifications.Dais
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Gold

/-!
# Unary inputs to anchors

Taking supper (ordinary), winnings, leases and radio as inputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Topology.Langlands

open Anchor Filter _root_.Topology
open scoped Ac

variable {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {E : Type*}

variable [GenericKit.{0}] {f : Fleet R p}
variable {r : Station I l y} {A : Badges} {μ : E → f.Single}

private lemma tight [U.CI]
    {w : ℝ} {e : I → E}
    (hv : ((pages r A μ).cap e).Valid U)
    (hp : ((pages r A μ).cap e).Paid U (r.Allows A) w) :
    ∃ L, (pages r A μ).Tight U (loose r A) w e L := by
  obtain ⟨L,k⟩ := Epic.has_reserve hv hp (fun _ _ le _ _ s => s.mono le)
  refine ⟨L, fun n ε pos => ?_⟩
  filter_upwards [k.fits ε pos, k.hits n ε pos] with i fit hit
  exact ⟨fit,fun x hx => hit _ ⟨x,hx,rfl⟩⟩

open PressureRoots
private lemma wins [U.CI] {ok : l.Quake → Prop} (w : f.Winnings l ok)
    (h : r.Valid U A) (fit : ∀ z ∈ A.slots, ok (r.v0.quake z)) :
    (pages r A μ).Wins U (Bank.double.tier r A) (r.s0.wage r.x ⊤ A) := by
  intro g ε pos
  obtain ⟨c,cp,low⟩ := g.thick
  obtain ⟨a,valid,earn⟩ := w r h fit c cp ε pos
  refine ⟨a, ?_, ?_⟩
  · simpa only [Notebook.arrays, pages, Reserve.top_mass, Reserve.top_unit,
      Station.unit, Station.mass] using valid
  · filter_upwards [earn,low] with i paid below e
    exact paid _ below (μ e)

variable [Serre.Available.{0}]

private lemma audible [U.CI] {k : ℕ} {x : l.RootDay (y k)}
    (radio : Fleet.Radio.{0} f l) (h : r.Valid U A) (o : (y k).Ordinary)
    (slots : A.slots = {k}) (ahead : ∀ i, ((r.v i).quake k).Ahead)
    (pnt : Fleck r.v k) (hp : pnt.FirstLight U x)
    (nw : S.clock.Native p ((y k).order false) pnt.blot.w)
    (q : ℝ) (pq : 0 < q) :
    (point r A pnt).Audible (pages r A μ) U q := by
  intro v mv d
  have pos := inv_pos.mpr pq
  have cone := (pnt.plinth o).stand.goodCone
  have wing : q⁻¹ • pnt.dir ∈ Crystal.wing (pnt.plinth o).stand.cone :=
    let z := cone.smul_mem pos (pnt.stand_dir o nw)
    ⟨subset_closure z, cone.pos z⟩
  obtain ⟨g,count,incl,cast⟩ := radio ⊤ (v := v) mv h (pnt.stand_good o hp _)
    (r.stand_staffed A pnt o h.flight slots) wing d
  refine ⟨g,count,?_⟩
  intro e hv
  have eq := r.stand_jobs_eq_field A pnt o (by simp [slots]) ahead nw
    ((pages r A μ).cap e) v pos
  have hear := cast (fun i => (μ (e i)).D) (fun _ => Fleet.Single.has _) hv
  rw [eq] at hear incl
  refine ⟨fun s hs => ⟨hear.writes _ hs, U.sees_mono (incl _ hs)⟩, ?_⟩
  exact fun z hz => (hear.hears z (fun s hs => hz s hs d (fun _ _ => le_rfl))).covers

def LeaseLaw (μ : E → f.Single) (l : S.Scope p) (D : Daylight S) : Prop :=
  ∀ {I : Type} {U : UFrame I} [U.CI] {y : ℕ → S.QuakeShape}
    {r : Station I l y} {A k} {a : Fleck r.v k} {j},
    Single r A → D.MornX U r A a j →
      (point r A a).Cleared (pages r A μ) U j

open FieldSetup.Scope

def Meal (μ : E → f.Single) (l : S.Scope p) : Prop :=
  ∀ {I : Type} {U : UFrame I} [U.CI] {y : ℕ → S.QuakeShape}
    {r : Station I l y} {A : Badges}, A.slots.card = 1 → A.Nonempty →
    r.Valid U A → (∀ k ∈ A.slots, (r.v0.quake k).InSeason) →
    ∀ x, let c := (pages r A μ).cap x
    c.Valid U ∧ c.Paid U (r.Allows A) (r.s0.wage r.x ⊤ A)

lemma spark {D : Daylight S}
    (meal : Meal μ l)
    (win : f.Winnings l Quake.InSeason)
    (lease : LeaseLaw μ l D)
    (ahead : ∀ q : l.Quake, q.shape.Ordinary → q.Ahead)
    (radio : Fleet.Radio.{0} f l)
    (co : ∀ {a} (x : l.RootDay a), IsCO (l.dayK x)) :
    Spark μ l D := by
  intro shape b C R law I e h A sub k slots mild v thru
  have := h.ci
  have ne : A.Nonempty := by
    have : k ∈ A.slots := by simp [slots]
    obtain ⟨_,u,_⟩ := Finset.mem_image.mp this
    exact ⟨_,u⟩
  have season := fun j (hj : j ∈ A.slots) => h.season j (Finset.image_subset_image sub hj)
  have both := meal (by simp [slots]) ne v season
  refine ⟨{
    thin := fun _ _ h => h.1
    slots := slots
    ordinary := law.ordinary
    native := law.native
    co := co b.root
    tight := ?_
    wins := wins win v season
    clear := ?_
    audible := ?_
  }, fun x => (both x).1⟩
  · exact fun x => tight (both x).1 (both x).2
  · intro a p eq
    exact lease mild {
      valid := v
      season := season k (by simp [slots])
      ordinary := law.ordinary
      slots := slots
      native := eq ▸ law.native
      lets := ⟨_,_,_,p,law.compact, fun _ hi => h.color _ (sub hi), law.pos, eq ▸ law.lower, thru⟩ }
  · intro a p eq q hq
    exact audible radio v law.ordinary slots (fun _ => ahead _ law.ordinary) a p
      (eq ▸ law.native) q hq.1

def QuietLaw (μ : E → f.Single) (l : S.Scope p) (D : Daylight S) : Prop :=
  ∀ {I : Type} {U : UFrame I} [U.CI] {y : ℕ → S.QuakeShape}
    {r : Station I l y} {A k} {a : Fleck r.v k} {j},
    Single r A → D.MornX U (mute r) A a j →
      (point (mute r) A a).Cleared (pages (mute r) A μ) U j

lemma lease {D : Daylight S}
    (meal : Meal μ l) (shadow : Shadow μ l) (quiet : QuietLaw μ l D) :
    LeaseLaw μ l D := by
  intro I U ci y r A k a j single m e
  obtain ⟨h,c⟩ := quiet single
    ⟨Mid.mute_valid m.valid,m.season,m.ordinary,m.slots,m.native,m.lets⟩ e
  let g := stage S (μ ∘ e)
  have : ∀ i, Subsingleton (Eval (g.C i)) := fun i => (μ (e i)).solo
  have shade : Mid.Shelter g r A U :=
    fun n ε pos => (shadow r m.valid n ε pos).mono fun i hi => hi (e i)
  have v := (meal (by simp [m.slots]) m.nonempty m.valid
    (fun z hz => by simp [m.slots] at hz; exact hz.symm ▸ m.season) e).1
  obtain ⟨_,_,_,fl,_,_,pos,low,_⟩ := m.lets
  exact ⟨v, Mid.market a (fun i => pos.trans_le (low i)) g h v m.valid shade m.slots
    (fl.cased m.native) c⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
