module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slate
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Warrant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Print
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Honor
import OAI.NumberTheory.Langlands.LatticeModifications.Wake
import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Price

/-!
## Frost from freezer

Suppose a properly instanced statute, read through a Watcher, matches
(on prelimit poses) a two-string slate after a controlled change of strings.
Then any printed activation fees pinned into a Full ward produce an Artifact.
This uses closedness of Touch-attestation and the wake guarantees.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

open Filter _root_.Topology Link Campaign Catkin Insertion
variable {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I} {r : Station I l y} {a : Badges}
    {B : Type} [Fintype B] [DecidableEq B] {Q : Shape (l.roster B)}
    {C : Scene Q l.field} {O : Layer Q} {M : Farm O} {K : Type}
variable {s : Statute M C} {w : Watcher r.v Q} {hv : w.view.Views a.slots}
variable {L : Patch l} {d δ : ℝ} {g : L.Around d δ r a} {t : ℝ} {b : Slate L K}
variable {h : M.Print K} {e : EPicR M.special.gd}

attribute [local instance] ordinaryAction

private lemma ward_attests (pr : s.Proper) :
    (s.ward r U a w hv e).Attests (r.Home U a) := by
  intro x _
  refine isClosed_closure.mem_of_tendsto
    (tendsto_pi_nhds.mpr fun i => pr.fee_tends i x) (Eventually.of_forall fun y => ?_)
  obtain ⟨z,hz⟩ := pr.touch
    ((l.setting B).plaques.diagram (w.label hv y.1 y.2))
    (w.back hv C y.1 y.2)
  exact subset_closure ⟨z,funext fun i => (hz i).symm⟩

open Tags.String in
def Flavor (s : Statute M C) (U : UFrame I) (g : L.Around d δ r a)
    (w : Watcher r.v Q) (hv : w.view.Views a.slots)
    (h : M.Print K) (t : ℝ) (b : Slate L K) : Prop :=
  ∀ᶠ i in U.f, ∀ x : r.poses a i, ∃ y,
    (∀ j, Synch t (g.bayCast j (y j)) ((x.pair (g.bay j)).string false)) ∧
    b y (fun j => x.label (g.bay j)) =
      ⟨s.raw w hv h.top i x, fun k => (h.tip k).map (fun u => s.raw w hv u i x)⟩

private lemma flavor_frost (pr : s.Proper) (hb : Flavor s U g w hv h t b) (z : ℝ) :
    Frost g t (h.roast (r.Home U a) (s.ward r U a w hv e) z) b z := by
  intro x hx ε εpos k
  let f (y : Σ i, r.poses a i) (u) := s.raw w hv u y.1 y.2
  let m (u) := (s.ward r U a w hv e).fee u x
  have tends (u) : Tendsto (fun y => f y u) x.f (𝓝 (m u)) := pr.fee_tends u x
  have act (l) : ∀ᶠ y in x.f,
      ¬ ((h.tip l).map m).Flat → ¬ ((h.tip l).map (f y)).Flat := by
    rw [eventually_imp_distrib_left]
    intro hn
    have dne {i j} (n : m i ≠ m j) : ∀ᶠ y in x.f, f y i ≠ f y j :=
      (((tends i).sub (tends j)).eventually_ne (sub_ne_zero.mpr n)).mono fun _ => sub_ne_zero.mp
    rcases not_and_or.mp hn with hn | hn
    · exact (dne hn).mono fun _ ne hf => ne hf.1
    · exact (dne hn).mono fun _ ne hf => ne hf.2
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hx
  have top := (tends h.top).add_const z
  have above := top.eventually (lt_mem_nhds (sub_lt_self _ εpos))
  have share := top.sub (tends (h.tip k).apex)
  have close := share.eventually (Metric.ball_mem_nhds _ εpos)
  filter_upwards [x.tendsto.eventually hb, act k, act l, above, close] with y hy hk hl' hu hc
  obtain ⟨day,hd,he⟩ := hy y.2
  refine ⟨day,hd,?_⟩
  rw [he]
  rw [dist_comm, Real.dist_eq] at hc
  exact ⟨⟨l,hl' hl.2⟩,hk,(sub_lt_iff_lt_add.mp hu).le,hc.le⟩

variable [Fintype K]
variable {A G : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    [Lattice G] [Ranked G] [Lowers G] [OrderBot G]
variable {P : Surface (U.Sky (r.poses a)) A} {V : Surface (U.Sky (r.poses a)) G}

lemma flavor_artifact {κ H v u : ℝ}
    (pr : s.Proper) (full : (s.ward r U a w hv e).Full V (r.Home U a))
    (hb : Flavor s U g w hv h t b)
    (ok : h.Valid κ e ((H / s.depth) • VDivR.scalar _))
    (ha : h.Award κ s.crop e v)
    (nn : 0 ≤ u) (nn' : 0 ≤ 1-u-u^2) (z : ℝ) :
    Artifact g P V b t z u (s.depth * κ) H (r.s0.sigma a *
      (u * (s.depth * κ) * (1-u-u^2) ^ Q.dim * v)) := by
  let ward := s.ward r U a w hv e

  let roast := h.roast (r.Home U a) ward z
  have att : ward.Attests (r.Home U a) := ward_attests pr
  refine ⟨roast, roast.halls, flavor_frost pr hb z, fun bd => ?_⟩
  have ok' : h.Valid κ ward.L (ward.const H) := ok
  refine ⟨ok'.good full.toReady att bd, fun rich earn => ?_⟩
  rw [← pr.dim]
  exact Farm.Print.guarantee ok' ha full.toReady att full.rich (full.through _)
    (fun _ hx => (full.toReady.fee_const _ _ hx).le) nn nn' z rich bd earn

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle
