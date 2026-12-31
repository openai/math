module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Sky.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Plug

/-!
# Relaying envelopes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


open scoped Ac
universe u
variable {I : Type u} {U : UFrame I}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]
variable {P : Depot I} {v : Viewport U} {X Y Z : Aerial C}

variable {J : Type u} {V : UFrame J}
variable {D : J → Ac.{0}} [∀ i, Abel (D i)] [∀ i, TauDepth (D i)] [∀ i, Measured (D i)]


structure Relay (x : Envelope P v X) (Q : Depot J) (w : Viewport V) (A : Aerial D) where
  stamp : Stamp Q
  pack : Sb (P.base v X) → Sb (Q.base w A)
  line : Sb (X.base v) → Sb (A.base w)
  bot : pack ⊥ = ⊥
  inf (a b) : pack (a ⊓ b) = pack a ⊓ pack b
  sup (a b) : line (a ⊔ b) = line a ⊔ line b
  cash (a) : pack ((x.stamp.cash v X).pull a) = (stamp.cash w A).pull (pack a)
  paid (a) : pack ((x.stamp.cash v X).push a) = (stamp.cash w A).push (pack a)
  bill (a) : pack ((x.stamp.bill v X).pull a) = (stamp.bill w A).pull (line a)
  sold (a) : line ((x.stamp.bill v X).push a) = (stamp.bill w A).push (pack a)



namespace Relay
variable {Q : Depot J} {w : Viewport V} {A B E : Aerial D}
  {x : Envelope P v X} {y : Envelope P v Y} {z : Envelope P v Z}
  (a : Relay x Q w A)
  (b : Relay y Q w B)
  (c : Relay z Q w E)

def issue : Envelope Q w A where
  stamp := a.stamp
  thin := a.pack x.thin
  floor := a.line x.floor
  full := by rw [← a.bill, ← a.inf, x.full, a.inf, a.cash, a.bot]

lemma mono : Monotone a.pack := fun u g le =>
  inf_eq_left.mp (by rw [← a.inf, inf_eq_left.mpr le])

lemma range : a.pack x.post.range = a.issue.post.range := a.paid _

lemma send (p) : a.line (x.post.send p) = a.issue.post.send (a.pack p) := by
  unfold Post.send Post.raise
  change a.line ((x.stamp.bill v X).push ((x.stamp.cash v X).pull p ⊓ _) ⊔ _) = _
  rw [a.sup, a.sold, a.inf, a.cash]
  rfl

lemma zero (g) : a.pack (x.post.zero g) = a.issue.post.zero (a.pack g) := by
  change a.pack ((x.stamp.cash v X).pull ⊥ ⊓ g) = _
  rw [a.inf, a.cash, a.bot]
  rfl

lemma shield {g} (h : x.post.Shield g) : a.issue.post.Shield (a.pack g) := by
  refine ⟨a.mono h.1, ?_⟩
  change a.issue.post.zero (a.pack g) ≤ (a.stamp.bill _ _).pull (a.line x.floor)
  rw [← a.bill, ← a.zero]
  exact a.mono h.2

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable [∀ i, LocalCore (D i)] [∀ i, SemTensor (D i)] [∀ i, TailTensor (D i)]
  [∀ i, StarTensor (D i)] [∀ i, WindowTensor (D i)]

lemma writes {s : Aerial.Sends X Y Z} {r : Aerial.Sends A B E}
    (h : x.Writes y z s)
    (ha : a.stamp.Adds b.stamp c.stamp)
    (hp : ∀ p q m, (P.split v s).Test p q m →
      (Q.split w r).Test (a.pack p) (b.pack q) (c.pack m))
    (hl : ∀ p q m, (s.split v).Test p q m →
      (r.split w).Test (a.line p) (b.line q) (c.line m)) :
    a.issue.Writes b.issue c.issue r := by
  obtain ⟨-,hf,p,q,hx,hy,h₁,h₂⟩ := h
  refine ⟨ha,hl _ _ _ hf,_,_,a.shield hx,b.shield hy,?_,?_⟩
  · rw [← b.zero]; exact hp _ _ _ h₁
  · rw [← a.zero]; exact hp _ _ _ h₂
end Relay

open Sky

def Stamp.up (x : Stamp P) : Stamp (deck P) :=
  ⟨fun i => x.d i.2, fun _ => x.d_nonneg _, fun i => x.rate i.2, fun _ => x.rate_nonneg _⟩

namespace Envelope
variable (x : Envelope P v X) (y : Envelope P v Y) (z : Envelope P v Z)

def up : Relay x (deck P) (high v) (X.outer W) where
  stamp := x.stamp.up
  pack p := scent v X (B := P.bus v X) (fun _ => p)
  line := e.see v X
  bot := (e.mix v X).blend_bot (X := fun _ => P.bus v X)
  inf p q := (e.mix v X).blend_inf (X := fun _ => P.bus v X) (fun _ => p) (fun _ => q)
  sup p q := (e.mix v X).blend_sup (X := fun _ => X.bus v) (fun _ => p) (fun _ => q)
  cash p := (e.mix v X).blend_pull (X := fun _ => P.bus v X) (Y := fun _ => P.bus v X)
    (fun _ => p) (fun _ i => tau (x.stamp.d i) _)
  paid p := (e.mix v X).blend_push (X := fun _ => P.bus v X) (Y := fun _ => P.bus v X)
    (fun _ => p) (fun _ i => tau (x.stamp.d i) _)
  bill p := (e.mix v X).blend_pull (X := fun _ => X.bus v) (Y := fun _ => P.bus v X)
    (fun _ => p) (fun _ => x.stamp.check v X)
  sold p := (e.mix v X).blend_push (X := fun _ => P.bus v X) (Y := fun _ => X.bus v)
    (fun _ => p) (fun _ => x.stamp.check v X)

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

omit [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] in
lemma up_sub (p) :
    x.up.pack ((X.sound v).sub (X := P.bus v X) p) =
    ((X.outer W).sound (high v)).sub (X := fun i => P.bus v X i.2) (fun i => p i.2) :=
  (e.mix v X).blend_sub (X := fun _ => P.bus v X) (fun _ => p)

variable {x y z} {s : Aerial.Sends X Y Z}

lemma Writes.up (h : x.Writes y z s) :
    x.up.issue.Writes y.up.issue z.up.issue (s.outer W) := by
  refine Relay.writes _ _ _ h ⟨fun _ => h.1.1 _, fun _ => h.1.2 _⟩ ?_ (fun _ _ _ => rise_line v s)
  intro p q m hp
  obtain ⟨a,b,c,rfl,rfl,rfl,h⟩ :=
    Sound.test_lift (X.sound v) (Y.sound v) (Z.sound v) (fun i => (P.arrow v s i).staram) hp
  rw [x.up_sub, y.up_sub, z.up_sub]
  refine Sound.test_sub ((X.outer W).sound (high v)) ((Y.outer W).sound (high v))
    ((Z.outer W).sound (high v)) (fun i => ((deck P).arrow (high v) (s.outer W) i).staram)
    (x := fun i => a i.2) (y := fun i => b i.2) (z := fun i => c i.2) ?_
  exact .of_forall fun i => h i.2

variable [∀ i, Subsingleton (Eval (C i))]

def play (x : Envelope P v X) (a : X.Watt) : Relay x P v a.target where
  stamp := x.stamp
  pack := (P.cord v a).play
  line := a.play v
  bot := Cord.play_bot (P.cord v a)
  inf := Cord.play_inf (P.cord v a)
  sup := a.play_sup v
  cash := (P.cord v a).carry_pull _ _ _ (fun i => (P.cord v a).linked_tau i (x.stamp.d i))
  paid := (P.cord v a).carry_push _ _ _ (fun i => (P.cord v a).linked_tau i (x.stamp.d i))
  bill := Cord.carry_pull _ _ _ _ (fun i => linked_bill P v a i (x.stamp.rate i))
  sold := Cord.carry_push _ _ _ _ (fun i => linked_bill P v a i (x.stamp.rate i))

lemma Writes.play (h : x.Writes y z s) (a : X.Watt) (b : Y.Watt) (c : Z.Watt)
    (f : a.gain.Feeds b.gain c.gain) :
    (x.play a).issue.Writes (y.play b).issue (z.play c).issue (s.watt a b c f) :=
  Relay.writes _ _ _ h h.1 (fun _ _ _ => depot_power P v s a b c f)
    (fun _ _ _ => line_power v s a b c f)

end Envelope

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
