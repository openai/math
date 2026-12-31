module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Hitch
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch

/-!
# Drawing a solution into Actual

Additional criterion for a stationary hookup (e.g. regular mission)
yielding a deterministic lift. Use e.g. traversing gauge recuts: the
same arithmetic acceleration, different scales.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Hitch

open Supply Emission Travel Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S T : Script} [Serre.Available.{0}]
variable {x : Year K S} {z : ℝ → Year K T}
variable (r : Hitch Unit x z)

def permits (w) (p : S.entry w) (q : T.entry w) : Prop :=
  ∀ {J} (V : UFrame J), (r.reel V (fun _ => ())).rel w p (fun _ => q)

/-- Callable with no width choice. -/
structure Proper : Prop where
  permits (w) (p : S.entry w) : ∃ q, r.permits w p q
  works {J} (V : UFrame J) : (r.reel V (fun _ => ())).Works V

def pick (p : S.Plan) : T.Plan :=
  fun w => Classical.epsilon (r.permits w (p w))

def draw (t : T.Request) (p : S.Record) : T.Record :=
  ⟨p.tray, (r.pick p.plan).repair, t.scale p.tray⟩

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {m : (S.theme I).Records} {B : (T.theme J).Patch}

abbrev strip (f : J → I) (B : (T.theme J).Patch) (m : (S.theme I).Records) :
    (T.theme J).Records :=
  fun j => r.draw (B j) (m (f j))

lemma pick_match {s p q} (h : Script.Plan.Match p q s) :
    Script.Plan.Match (r.pick p).repair (r.pick q).repair s := by
  intro w hw
  induction w using WellFounded.induction (wellFounded_lt (α := Sigils)) with
  | h w ih =>
    have e : r.pick p w = r.pick q w := by rw [pick,h w hw]; rfl
    rw [Script.Plan.repair_eq, Script.Plan.repair_eq (r.pick q), e]
    exact T.localize _ fun a ha => ih _ ha (ha.1.trans hw)

lemma agree_strip {f : J → I} (hf : Tendsto f V.f U.f)
    {d : Deck U} {e : Deck V} (sy : d.Sync f e) {C n}
    (a : Theme.Agree d m n) :
    Theme.Agree e (r.strip f B m) (r.strip f C n) := by
  filter_upwards [hf.eventually a] with j hj
  refine r.pick_match ?_
  rw [← sy.tray]
  exact hj

variable {r} {d : Deck U} {b : U.Branch V}

lemma Proper.links (h : r.Proper)
    (s : ∀ᶠ i in U.f, (m i).Sound)
    (W : J → ℝ) :
    (r.shift b (fun _ => ()) W).Links m (r.strip b.base B m) where
  tray := .of_forall fun _ => rfl
  reel := by
    filter_upwards [s] with i v
    refine (h.works (b.over i)).repair v.on_tray
      (y := fun j => r.pick (m.plan (b.base j))) ?_
    intro w _
    apply (h.works (b.over i)).congr _ (Classical.epsilon_spec (h.permits w (m.plan i w)) (b.over i))
    filter_upwards [b.back i] with j ej
    rw [ej]
    rfl

lemma Proper.ok (h : r.Proper)
    {e : Deck V} (sy : d.Sync b.base e)
    {A : (S.theme I).Patch}
    (p : (r.cable b (fun _ => ())).Passage b d A B)
    (s : A.OK d m) :
    B.OK e (r.strip b.base B m) := by
  have t : ∀ᶠ j in V.f, (r.strip b.base B m).tray j = e.tray j :=
    (b.tendsto.eventually s.tray).mono fun j t => t.trans (sy.tray j)
  have g : (r.cable b (fun _ => ())).Goes d m (r.strip b.base B m) :=
    (Shift.links_iff sy s.tray t).mp (h.links (s.sound sy.left) (fun _ => 0))
  refine ⟨⟨Agenda.on_repair e (fun j => r.pick (m.plan (b.base j))),
    Theme.Cable.Passage.checks sy p s g⟩,t,?_⟩
  filter_upwards [t] with j v
  rw [← v]
  intro _ _
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Hitch
