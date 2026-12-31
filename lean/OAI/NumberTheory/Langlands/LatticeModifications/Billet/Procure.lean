module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Activation
public import OAI.NumberTheory.Langlands.LatticeModifications.Gild.Fare

/-!
Stock procurement and activation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {R : Type}

section
variable {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {M : Type} (a : Gem g M) (P : M → Prop)

abbrev liveGem : Gem g {x // P x} where
  base := a.base
  pose m := a.pose m.val
  foot m := a.foot m.val

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] [Serre.Available] in
lemma live_cut {toll Y} (h : a.Cut toll Y)
    (live : ∀ m, (a.trace m).Nonempty → P m) :
    (liveGem a P).Cut toll Y := by
  refine ⟨h.mono, fun m => h.lit m.val, fun m => h.pays m.val, ?_⟩
  intro B ε hb he
  obtain ⟨V,fin,H,hH,c⟩ := h.sweep hb he
  refine ⟨_,fin.preimage Subtype.val_injective.injOn,H,hH,?_⟩
  intro D hd
  obtain ⟨N,s⟩ := c D hd
  refine ⟨N,?_⟩
  intro x τ ht
  obtain ⟨w,hw,b⟩ := s x τ ht
  refine ⟨w,hw,b.paradigm,b.bound,?_⟩
  intro κ y u hk hy hu high
  exact b.shines hk hy hu fun m hm i =>
    high ⟨m,live m ⟨_,i⟩⟩ hm i

end

section
variable {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {z : (g.shape g.base).Center}

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] [Serre.Available]

lemma restock {r} {X Y : Set (Root g)} {o : Locker.Request z} {b : o.Package}
    (x : (o.salon b X).Stock r) (fin : Y.Finite) (adm : (o.salon b Y).L.Admits Y) :
    (o.salon b Y).Stock r := by
  cases o <;> exact Salon.stock x.mist x.valid.ordinary x.tour
    x.valid.weave x.valid.ready fin adm

lemma stock_Y {Y : Set (Root g)} (o : Locker.Request z) (b : o.Package) :
    (o.salon b Y).Y = Y := by
  cases o <;> rfl

end

namespace Exhibit

open Gild

variable {L : Lineup W R} {m} {e : Exhibit L m} {b : e.Tokens}

omit [VelocityKit] [Serre.Available]

theorem procure {r} (fare : ∀ d, Fare (L.g d))
    (good : e.Good) (fund : e.Fundable r b) :
    ∃ Y : L.Caches, (∀ d, (e.salon b Y d).Stock r) ∧ ∀ v, e.Parcel b Y v := by
  choose Y fin cut using fun d => (fare d).jewel (L.center m d) e.s
    (e.map d) (e.mask d) good.proper
  let f d v := jewelGem (L.g d) (L.center m d) e.s (e.map d) (e.mask d) v
  have ok (d v) : (f d v).Cut ((e.salon b Y d).L.toll v) (Y d) := by
    unfold Salon.L
    rw [show (e.salon b Y d).W = _ from good.window d (b d) (Y d)]
    exact cut d _ v
  refine ⟨Y, ?_, ?_⟩
  · intro d
    obtain ⟨X,x⟩ := fund d
    apply restock x (fin d)
    exact fun v => ⟨_,inferInstance,f d v, ok d v⟩
  · intro v
    let P : Fin v.n × (e.s.I → ℤ) → Prop :=
      fun x => (v.mask x.1).carrier.Nonempty
    refine ⟨{x // P x},?_,fun d => liveGem (f d v) P, ?_,?_⟩
    · infer_instance
    · intro d
      change (liveGem _ _).Cut ((e.salon b Y d).L.toll v)
        (((e.request d).salon (b d) (Y d)).Y)
      rw [stock_Y]
      apply live_cut _ _ (ok d v)
      rintro p ⟨_,δ,hδ,_⟩
      exact ⟨δ,hδ⟩
    · intro p
      exact ⟨p.val.1,p.property,p.val.2,fun _ => ⟨rfl,rfl⟩⟩

end Exhibit

end OAI.NumberTheory.Langlands.LatticeModifications.Billet
