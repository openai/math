module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Launch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Net
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Leeway

/-!
# The T wind
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open Supply PIT Emission Cuisine Stereo DG _root_.CategoryTheory Seawall Filter Topology

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable (π : (W.bind Z).Reindex U) (h : Perch x U t.fx t.fy m)
  (p : x.Buttons) (s : ℕ → ℕ) (σ : Tide.Strait t)
  (r : Recipe U (x.lamp m) M)
  (rs : ∀ i, Recipe (Z i) (Tide.rowLamp π x m i) M)
  (Ω : M)

open Stand Drape

-- Cheaper through definitional seams in the venue and graph categories.
set_option backward.isDefEq.lazyProjDelta false

variable {π h σ r rs Ω} {l : Aglet I}
local notation "T₀" => h.cart σ r Ω l
local notation "Ts" => carts π h σ rs Ω l

variable (π h σ r rs Ω l) in
structure Mistral where
  camp : Camp π h σ r rs Ω
  spring : Spring π h l
  dry : (T₀).Voucher (T₀).hull
  ok : L → Prop
  large : ∀ᶠ i in W.f, ok i
  wet i : ok i → (Ts i).Voucher (Ts i).hull
  tick : h.tY.Packet
  lasts i : ok i → Lasts π tick i
  hot : (T₀).HotY tick
  burns i (a : ok i) : (Ts i).HotY (retick tick i (lasts i a))

namespace Mistral

variable (b : Mistral π h σ r rs Ω l)

abbrev net (v : Nut π h) : NetX σ r rs Ω l v b.tick where
  dry := ⟨_,b.dry.X _ _ b.hot⟩
  ok i := b.ok i ∧ Shell v i
  large := b.large.and v.eligible
  shell _ a := a.2
  lasts i a := b.lasts i a.1
  wet i a := ⟨_,(b.wet i a.1).X _ _ (b.burns i a.1)⟩

abbrev flat := (((T₀).TPlane b.tick).post (fx π h).h).pre (lands π h)
abbrev pack i a := (Ts i).TPlane (retick b.tick i (b.lasts i a))

def boat (v : (berth π h).Obj) z : Boat (slip π h) b.flat b.pack v z where
  on := (b.net v).ok
  active _ a := a.1
  ok _ a := a.2
  m := b.camp.mx.launch (b.net v).invoice (b.net v).retaking
  floats := b.camp.mx.launch_floats (b.net v).invoice (b.net v).retaking
    (b.camp.clearsX b.spring (b.net v) b.hot)

theorem runs (v : (berth π h).Obj) {x y} (f : x ⟶ y) :
    Runs (b.boat v x) (b.boat v y) f := by
  obtain rfl : x = y := Subsingleton.elim _ _
  have e : b.flat.thread v f = 𝟙 _ := (fx π h).h.map_id _
  refine ⟨labelHaul (b.boat v x).m.straight e.symm, .of_forall fun i a _ => ?_⟩
  exact BUP.Moor.Haul.sees_straight i a

theorem swims {v w} (e : (berth π h).edge v w) z :
    Swims (b.boat v z) (b.boat w z) e := by
  let a := b.net v
  let d := b.net w
  let f := ((T₀).TPlane b.tick).wire ((lands π h).map e) z
  let s := Freight.haul ((T₀).wy b.tick) e.shoot
  obtain ⟨t',ht⟩ := b.camp.mx.signal_haul a.clip d.clip a.invoice d.invoice
    a.retaking d.retaking (f := f) (s := s)
    (b.dry.moveX (v := nut v) (w := nut w) b.hot e)
  refine ⟨t', ht.mono fun i h' k u y => h' u y _ ?_⟩
  exact (b.wet i u.1).moveX (v := nuts v i u.2) (w := nuts w i y.2)
    (b.burns i u.1) ((slip π h i).map e k u.2 y.2)

theorem regatta : Nonempty (Regatta (slip π h) b.flat b.pack pointHigh) :=
  ⟨⟨fun _ _ => True, fun _ => .of_forall fun _ => trivial,
    fun v z _ => b.boat v z,
    fun v _ _ f _ _ => b.runs v f,
    fun e => .of_forall fun z _ _ => b.swims e z⟩⟩

end Mistral

theorem windT
    (camp : Camp π h σ r rs Ω)
    (g : Spring π h l)
    (back : (T₀).Backing)
    (many : ∀ᶠ i in W.f, (Ts i).Backing)
    (p : h.tY.Packet) (hp : (T₀).HotY p)
    (u : L → Prop) (large : ∀ᶠ i in W.f, u i)
    (f : ∀ i, u i → (slice π h i).tY.Packet)
    (hf : ∀ i e, Retook π p i (f i e) ∧ (Ts i).HotY (f i e)) :
    ∃ (a : L → Prop) (sub : ∀ i, a i → u i),
      (∀ᶠ i in W.f, a i) ∧
      Nonempty (Regatta (slip π h)
        ((((T₀).TPlane p).post (fx π h).h).pre (lands π h))
        (fun i e => (Ts i).TPlane (f i (sub i e))) pointHigh) := by
  have step i (q : (slice π h i).tY.Packet) (hq : q.val = retag π p i) :
      ∃ d : Lasts π p i, q = retick p i d := by
    obtain ⟨_,ok⟩ := q
    cases hq
    exact ⟨ok,rfl⟩
  choose last eq' using fun i e => step i (f i e) (hf i e).1
  have eq : f = fun i e => retick p i (last i e) := funext fun i => funext (eq' i)
  subst f
  let b : Mistral π h σ r rs Ω l :=
    ⟨camp,g,back.ticket.some,fun i => u i ∧ (Ts i).Backing, large.and many,
      fun _ h => h.2.ticket.some,p,fun i h => last i h.1,hp,fun i h => (hf i h.1).2⟩
  exact ⟨b.ok,fun _ h => h.1,b.large,b.regatta⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
