module

public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Honor

/-!
# Collection in another chart

A pose returns in the limit venue, realizing the back strings in the base
orientation and approximating the back strings at any other orientation.
Thus we can use interchangeable stickers set in the various orientations.

We use this to widen coverage from Home to the Inlet of a chosen orientation.
Compare `Campaign.SettlementTail`, widening in the base orientation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Filter Campaign Wall

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
    {I : Type} {U : UFrame I}
    {g : Rise l B} {Z : Finset ℕ}

def post (G : g.Guard y Z) (v : I → Venue l y) (u : B → Bool) :
    Watcher v (g.shape u) where
  view := G.viewAt u
  scene i := g.scene u (G.tags (v i))
  sees i := G.seesAt u (v i)

def Returns (U : UFrame I) (v : I → Venue l y) (v0 : Venue l y) (G : g.Guard y Z) :=
  ∀ (u : B → Bool) (d : ℝ), ∀ᶠ i in U.f, ∀ x : (v i).Pose Z,
    ∃ z : g.Sites (G.tags v0),
      Rise.strings g.base z = (G.watcher v).back G.views _ i x ∧
      (post G v u).back (G.viewsAt u) _ i x ∈
        (g.scene u (G.tags v0)).ball (Rise.strings u z) d

variable {O : Layer (g.shape g.base)} {M : Farm O}
    {r : Station I l y} {a : Badges} {v : Viewport U}
    {A : Type*} [Lattice A] {P : Surface (U.Sky (r.poses a)) A}
    {G : g.Guard y a.slots}
    {s : Statute M (g.scene g.base (G.tags r.v0))} {L : AG.EPicR M.special.gd}
    {d : AG.VDivR M.param}
    {u : B → Bool}

local notation "C" => g.scene u (G.tags r.v0)
local notation "w" => post G r.v u
local notation "hv" => G.viewsAt u
local notation "side" => Watcher.side w hv
local notation "fee" => Ward.fee (s.ward r U a (G.watcher r.v) G.views L) d

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

lemma switch (ret : Returns U r.v r.v0 G) {f : Lens (C)} {c : ℝ}
    {h : Sticker (l.setting B).plaques (C).Strings}
    (cash : LiveCash r a v P w hv f)
    (steady : f.Steady c) (reg : h.Regular (C).ball c) (trap : f.Trap h)
    (eq : ∀ z b, h b (Rise.strings u z) = s.post d b (Rise.strings g.base z))
    {x} (cov : P.Covers x (r.Home U a) fee) :
    ∀ t, t ∘ G.slot = u → P.Covers x (r.Inlet U a t) fee := by
  intro t ht
  have align (z : a.slots) : side z = t z := by
    obtain ⟨i, rfl⟩ := G.index.surjective z
    exact ((w).side_slot hv i).trans (congrFun ht.symm i)
  have changeSide : r.Inlet U a side = r.Inlet U a t := by
    unfold Station.Inlet
    refine Set.iUnion_congr fun n => congrArg _ (Set.ext fun _ =>
      and_congr_right fun _ => forall_congr' fun z => ?_)
    rw [align z]
  rw [← changeSide]
  let pay := fun y : Σ i, r.poses a i =>
    h.atD ((w).label hv y.1 y.2) ((w).back hv (C) y.1 y.2)
  have same : (fee) = voice pay := by
    funext t
    unfold Statute.ward voice
    dsimp
    unfold limUnder
    congr 1
    apply Filter.map_congr
    filter_upwards [t.tendsto.eventually (ret u c)] with y hy
    obtain ⟨z,e,b⟩ := hy y.2
    symm
    unfold Statute.raw Sticker.atD
    rw [← e, ← eq]
    exact reg.plateau c le_rfl _ _ _ b
  have air : Airworthy pay :=
    let ⟨k,hk⟩ := reg.bounded
    ⟨k, fun _ => hk ..⟩
  have take (state : Sounding) :
      ((w).roll r a hv (C) (ordinary l B) state).Strikes P x h.atD ↔
        P.Covers x (state.dom side r U a) fee := by
    erw [same, ← ordinary_country («C» := C)]
    apply Registry.strikes_voice air
    intro _ _ _ _ _ p
    obtain ⟨_,_,_,(rfl : _ = _),rfl⟩ := p
    rfl
  obtain ⟨_,dp,sub⟩ := ((w).home r U a hv).below
  exact (take .ord).mp (cash.fill _ _ _ dp steady reg trap _
    ((take (.depth _)).mpr (cov.subdomain sub)))

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
