module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tread
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tow.Track
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Towing with replenishment

Syntactic same-marker PM core. Reserve a role-spare inventory; obtain
an auxiliary stock fresh against it, with bridge ammo at a width
approximating both requested year width functions from below. For
moment endpoints, Y is auxiliary freight inventory: if the moments
are fresh against Y, so are the nodes. We also preserve regularity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type} {M : Machine I} {s : Station I} {x : Qty}
  {y z u : I → Qty} {m : I → Marker}
  {S E Y : I → Tokens} {a b : Batch M.N} {r : Region M}

namespace Tow

structure Extra (s : Station I) (S E : I → Tokens) : Prop where
  allowed : Allowed s.U s.K s.F E
  spare : Spare s.U E
  regular : ∀ᶠ i in s.U.f, (E i).Regular
  fresh : ∀ᶠ i in s.U.f, Disjoint (E i) (S i)
  before : ∀ᶠ i in s.U.f, ∀ m : Marker, m.word ⊆ (s.K i).tokens → (s.K i).Before (E i) m.word

structure Cache (s : Station I) (u : I → Qty) (S E : I → Tokens) : Prop extends Extra s S E where
  width : ∀ᶠ i in s.U.f, ∃ A B : Tokens,
    A ∪ B = E i ∧ Disjoint A B ∧ A.width = u i ∧ B.width = -u i

theorem Extra.mono (k : Extra s S E) (f : ∀ᶠ i in s.U.f, Y i ⊆ S i) :
    Extra s Y E :=
  { k with fresh := (k.fresh.and f).mono fun _ p => p.1.mono_right p.2 }

theorem Cache.bridge (k : Cache s u S E) (f : ∀ᶠ i in s.U.f, Y i ⊆ S i)
    (v : Allowed s.U s.K s.F Y) (m : I → Marker) :
    Bridge s.U s.K m u Y E := by
  filter_upwards [k.width,(k.toExtra.mono f).fresh,k.before,v.valid]
    with i w t g v using ⟨t,(fun h => g _ (h.trans v)),w⟩

/-- Extra syntactic premise, to be supplied from opening lanes. -/
def Replenishes (s : Station I) :=
  ∃ l, Supply.Growing s.U l ∧ ∀ u, Wallet s.U s.F l u →
    ∀ S, RoleSpare s.U S → ∃ E, Cache s u S E

theorem Replenishes.ramp (k : Replenishes s)
    (p : Near s y x) (q : Near s z x) (g : Abuts s.U y z)
    (d : RoleSpare s.U S) :
    ∃ u, Ramp s x u y ∧ Ramp s x u z ∧ ∃ E, Cache s u S E := by
  obtain ⟨l,gr,f⟩ := k
  obtain ⟨u,w,v,t⟩ := p.common_ramp q g gr
  exact ⟨u,v,t,f _ w _ d⟩

def Avoids (s : Station I) (a : Batch M.N) (Y : I → Tokens) :=
  ∀ᶠ i in s.U.f, Disjoint (a.use i) (Y i)

def ClearWake (s : Station I) (a : Batch M.N) :=
  ∀ᶠ i in s.U.f, (a.use i).Regular

end Tow

variable {c : ℝ}
open Tow

theorem Moment.rides (h : Moment s a x y m c) : Rides s.U s.K m a y :=
  h.deck.mono fun _ => And.left

theorem Moment.towStable (h : Moment s a x y m c) (g : Avoids s a Y)
    (k : Extra s Y E) (p : Ramp s x u y) (e : Abuts s.U z y)
    {P : Prop} (f : P → ClearWake s a) :
    Stable s.U s.K m u E
      (fun d w => Moment s d x w m c ∧ Abuts s.U z w ∧
        Avoids s d Y ∧ (P → ClearWake s d)) a y := by
  intro d w eq ride wt sub
  refine ⟨⟨?_,(ride.and h.deck).mono fun _ q => ⟨q.1,q.2.2⟩,
    (h.allowed.union k.allowed).mono sub, (h.spare.union k.spare.roleSpare).mono sub,
    h.mass.congr' (wt.symm.mul (.refl ..))⟩, ?_, ?_, ?_⟩
  · rcases eq with rfl|rfl
    · exact h.near
    · exact p.near
  · rcases eq with rfl|rfl
    · exact e
    · exact e.trans p.abuts.symm
  · filter_upwards [g,k.fresh,sub] with i a b c
    exact (Finset.disjoint_union_left.mpr ⟨a,b⟩).mono_left c
  · intro t
    filter_upwards [f t,k.regular,sub] with i a b c
    exact (a.union b).mono c

theorem Tow.Replenishes.tow (k : Replenishes s)
    (wealth : ∀ᶠ i in s.U.f, Spigot.Supply (M.bench i).rank)
    (hr : BankZone s.U r)
    (p : Moment s a x y m c) (q : Moment s b x z m c) (g : Abuts s.U y z)
    (sp : RoleSpare s.U Y) (av : Avoids s a Y) (bv : Avoids s b Y) :
    Track s.U r
      (fun d w => Moment s d x w m c ∧ Abuts s.U y w ∧ Avoids s d Y ∧
        (ClearWake s a ∧ ClearWake s b → ClearWake s d)) a y b z := by
  obtain ⟨u,ry,rz,E,t⟩ := k.ramp p.near q.near g ((p.spare.union q.spare).union sp)
  have e := t.toExtra.mono (Eventually.of_forall fun _ => Finset.subset_union_right)
  exact (t.bridge (Eventually.of_forall fun _ => Finset.subset_union_left)
    (p.allowed.union q.allowed) m).tow wealth hr p.rides q.rides ry.le rz.le
      (p.towStable av e ry (.refl ..) And.left) (q.towStable bv e rz g And.right)

theorem Tow.Replenishes.moment (k : Replenishes s)
    (wealth : ∀ᶠ i in s.U.f, Spigot.Supply (M.bench i).rank)
    (hr : BankZone s.U r)
    (p : Moment s a x y m c) (q : Moment s b x z m c) (g : Abuts s.U y z) :
    Track s.U r (fun d w => Moment s d x w m c ∧ Abuts s.U y w) a y b z :=
  (k.tow wealth hr p q g .empty
    (Eventually.of_forall fun _ => Finset.disjoint_empty_right _)
    (Eventually.of_forall fun _ => Finset.disjoint_empty_right _)).mono
      fun _ _ h => ⟨h.1,h.2.1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
