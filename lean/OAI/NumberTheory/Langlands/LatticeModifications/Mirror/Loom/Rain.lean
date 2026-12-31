module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.ViewPile

/-!
# Rain

Relaying a family of multipliers to a stepped window.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mirror
open scoped Ac
open Palet RotorSet TFun

variable {N N' C C' K : Ac.{0}} [Tensor N] [Tensor N'] [Tensor K]
variable [Abel C] [Measured C] [Abel C'] [Measured C']
variable {α ι κ : Type}

open Filter Topology
variable {I : Type} {U : UFrame I} {A : I → Gear}

namespace Loom

open CategoryTheory.Langlands

variable (L : Loom U A)

theorem rank_tag {X : L.P.cat} {r : ℝ} (h : ∀ i, (A i).c.rank (X.val i) = r) :
    L.H.c.rank (L.e X) = r :=
  tendsto_nhds_unique (L.rank X) (tendsto_const_nhds.congr fun i => (h i).symm)

@[instance_reducible]
def line (a : ∀ i, (A i).N) {r : ℝ} (h : ∀ i, (A i).c.rank (a i) = r) : L.P.cat :=
  ⟨Ac.piObj a, L.mem _ ⟨r, .of_forall fun i => (h i).le⟩⟩

theorem ranks (hA : ∀ i, (A i).On) (r : ℝ) (hr : 0 < r) :
    ∃ M, L.H.c.rank M = r := by
  choose a h using fun i => (hA i).ranks r hr
  exact ⟨L.e (L.line a h), L.rank_tag h⟩

section
variable (Y : L.P.cat) (x : ∀ i, Spigot (Y.val i)) (hx : ∀ i, (A i).c.rank (x i).carrier = 1)

@[instance_reducible]
def seed (x : ∀ i, Spigot (Y.val i)) (hx : ∀ i, (A i).c.rank (x i).carrier = 1) :
    Spigot Y :=
  ⟨L.line _ hx, L.P.liftMor <| Ac.piMor (fun i => (x i).val)⟩

def rain (x : ∀ i, Spigot (Y.val i)) (hx : ∀ i, (A i).c.rank (x i).carrier = 1) :
    Spigot (L.e Y) :=
  Relay.drop L.e (aid _) (L.seed Y x hx)

theorem seed_rank :
    L.H.c.rank (L.e (L.seed Y x hx).carrier) = 1 :=
  L.rank_tag hx

theorem dive (V : L.P.cat) (S : L.Fam (Y ⊗ₒ V))
    (h : ∀ i, (A i).c.Dives (V.val i) (S i) (x i))
    {W : L.H.N} (q : IsoA (L.e V) W) {T : L.H.c.Cut (L.e Y ⊗ₒ W)}
    (m : L.H.c.Moves (L.knit (Y ⊗ₒ V) S) (L.e.pairWire (aid _) q.hom) T) :
    L.H.c.Dives W T (L.rain Y x hx) := by
  choose D hd t ht using fun i => (h i).witness
  let E := L.line _ hd
  let r := L.seed Y x hx
  let s : IsoA r.carrier (V ⊗ₒ E) := L.P.liftIso (Ac.piIso t)
  obtain ⟨j,hj⟩ := Relay.exists_iso L.e (.refl _) (Relay.pair L.e q (.refl _)) s
  refine ⟨L.seed_rank Y x hx, L.e E, L.rank_tag hd, j, ?_⟩
  let f := r.val ≫ₐ Y ◁ₐ s.hom ≫ₐ (tAssoc ..).inv
  have k := L.leads f (fun _ => ⊤) (fun i => (A i).c.wr (S i) (E.val i)) (.of_forall ht)
  rw [top] at k
  exact (L.H.c.moves_aid _).word
    ((L.moves_wr _ S E).inv.seq (m.wr _)) k
    ((Relay.match_drop L.e (aid _) r).seq ((hj.wl (aid _)).seq (Matches.assoc ..).inv))

end

@[instance_reducible]
def atFun (i : I) : TFun L.P.cat (A i).N where
  toAF := L.part i
  mul _ _ := .refl _
  unit := .refl _
  mul_nat _ _ := by apply StrictTFun.mul_nat; rfl
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

theorem at_pair (i : I) (X Y : L.P.cat) :
    (L.atFun i).pairWire (aid ((L.atFun i) X)) (aid ((L.atFun i) Y)) = aid _ := by
  change aid _ ≫ₐ _ = _
  erw [tMap_aid,Mor.aid_seq]
  rfl

variable {J : ∀ i, TFun K (A i).N}
variable (m : ∀ X, L.P.mem (TFun.pi J X))

abbrev base (m : ∀ X, L.P.mem (TFun.pi J X)) :=
  L.P.liftT (TFun.pi J) m

@[instance_reducible]
def atClasp (i : I) : Relay.Clasp (L.atFun i) (L.base m) (J i) where
  pin V := .refl _
  square f := by
    change (J i).map f ≫ₐ aid _ = aid _ ≫ₐ (J i).map f
    simp
  mul V W := by
    change ((J i).mul V W).hom ≫ₐ aid _ =
      (L.atFun i).pairWire (X := L.base m V) (Y := L.base m W) (aid _) (aid _) ≫ₐ ((J i).mul V W).hom
    erw [at_pair,Mor.aid_seq,Mor.seq_aid]

theorem drop_seed (i : I) {V : K} (x : ∀ i, Spigot (J i V)) (hx) :
    (L.atClasp m i).drop (L.seed (L.base m V) x hx) = x i := by
  change (⟨(x i).carrier, (x i).val ≫ₐ (L.atFun i).pairWire (X := L.base m V) (Y := (L.seed (L.base m V) x hx).carrier)
    (aid _) (aid _)⟩ : Spigot _) = _
  erw [at_pair,Mor.seq_aid]; rfl

@[instance_reducible]
def upClasp : Relay.Clasp L.e (L.base m) ((L.base m).seq L.e) :=
  Relay.ofTI (.refl _)

theorem at_moves (V : K) (S : L.Fam (L.base m V)) (E : L.P.cat) (i : I) :
    (A i).c.Moves ((A i).c.wr (S i) (E.val i))
      ((L.atFun i).pairWire (Y := E) ((L.atClasp m i).pin V).hom (aid _))
      ((A i).c.wr (S i) (E.val i)) := by
  change (A i).c.Moves _ ((L.atFun i).pairWire (X := L.base m V) (Y := E) (aid _) (aid _)) _
  erw [at_pair]
  exact (A i).c.moves_aid _

theorem up_moves (V : K) (S : L.Fam (L.base m V)) (E : L.P.cat) :
    L.H.c.Moves (L.knit (L.base m V ⊗ₒ E) (fun i => (A i).c.wr (S i) (E.val i)))
      (L.e.pairWire ((L.upClasp m).pin V).hom (aid (L.e E)))
      (L.H.c.wr (L.knit (L.base m V) S) (L.e E)) := by
  change L.H.c.Moves _ (L.e.pairWire (aid _) (aid _)) _
  erw [pairWire,tMap_aid,Mor.seq_aid]
  exact (L.moves_wr _ S E).inv

variable [Finite α] [Finite ι] [Finite κ]
variable {Y : α → K} {X : ι → K} {Z : κ → K} {b : Board Y X Z}

theorem pay (hb : b.Valid)
    (x : ∀ i j, Spigot (J i (Y j))) (hx : ∀ i j, (A i).c.rank (x i j).carrier = 1)
    (s : ∀ i k, (A i).c.Cut (J i (X k))) (t : ∀ i k, (A i).c.Cut (J i (Z k))) :
    Tendsto (fun i => (b.map (J i)).pay (A i).c (s i) (t i) (x i) / (A i).c.W) U.f
      (𝓝 ((b.map ((L.base m).seq L.e)).pay L.H.c
        (fun k => L.knit (L.base m (X k)) (fun i => s i k))
        (fun k => L.knit (L.base m (Z k)) (fun i => t i k))
        (fun j => L.rain (L.base m (Y j)) (fun i => x i j) (fun i => hx i j)) / L.H.c.W)) := by
  let y (j) := L.seed (L.base m (Y j)) (fun i => x i j) (fun i => hx i j)
  let r := Mixer.make y
  let f (k j) := ((b.map (L.base m)).entry k j).eval r
  let p := Relay.price (g := L.H.c) (L.upClasp m) hb y
    (fun j => L.seed_rank ..) _ _ _ _
    (fun k => L.up_moves m (X k) (fun i => s i k) r.C)
    (fun k => L.up_moves m (Z k) (fun i => t i k) r.C)
  change Tendsto _ _ (𝓝 ((b.map ((L.base m).seq L.e)).pay L.H.c _ _
    (fun j => (L.upClasp m).drop (y j)) / _))
  rw [p]
  apply (L.charge (fun k i => (A i).c.wr (s i k) (r.C.val i)) f
    (fun k i => (A i).c.wr (t i k) (r.C.val i))).congr
  intro i
  have pi := Relay.price (g := (A i).c) (L.atClasp m i) hb y
    (fun j => hx i j) (s i) (t i) _ _
    (fun k => L.at_moves m (X k) (fun i => s i k) r.C i)
    (fun k => L.at_moves m (Z k) (fun i => t i k) r.C i)
  have ei : (fun j => (L.atClasp m i).drop (y j)) = x i :=
    funext fun j => L.drop_seed m i (fun i => x i j) (fun i => hx i j)
  rw [ei] at pi
  exact congrArg (· / (A i).c.W) pi.symm

end Loom
end OAI.NumberTheory.Langlands.LatticeModifications.Mirror
