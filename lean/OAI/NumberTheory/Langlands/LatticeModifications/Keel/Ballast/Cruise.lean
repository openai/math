module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast.Mate
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ordinary

/-!
# A stake in a pivot: row responses
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast

open Supply PIT Course Filter
open scoped Ac Topology

open Cube

variable {I : Type} {M : Machine I} {p : Lamps M} {J : UFrame ℕ} {s : Station I}
variable {k : ℚ → Bool → Plate p} {v : ℕ → ℚ → Bool → Plate p} {a A : ℚ} {ε : ℕ → ℚ}
variable {n : ℕ} {w : Qty} {b : ℚ}

/-- A stride whose fees run in the vertical plates. -/
structure Cruise (J : UFrame ℕ) (s : Station I) (k : ℚ → Bool → Plate p)
    (v : ℕ → ℚ → Bool → Plate p) (a A : ℚ) (ε : ℕ → ℚ)
    (w : Qty) (b : ℚ) (t : ℕ → Stride M n) : Prop where
  L : Laminate J s k v a A ε
  live : XP.Live s.F a w b
  ok : ∀ᶠ j in J.f, (t j).Valid s w b
  vp : ∀ᶠ j in J.f,
    Footlights s (fun _ => s.Open) (along s.F A (v j)) (XP.head s.F A) w b (t j).op

abbrev row {Z : Type} (g : Year I → Z) (j : ℕ) (i : I) := g ⟨j,i⟩

/-- Dot: ordinary stake in each row. -/
def Dot (J : UFrame ℕ) (s : Station I)
    (m : Year I → Marker) (x : Qty) (D : Year I → Tokens) : Prop :=
  ∀ᶠ j in J.f, Mate s x (row D j) (row m j)

def Ready (J : UFrame ℕ) (s : Station I)
    (m : Year I → Marker) (D S : Year I → Tokens) : Prop :=
  ∀ᶠ j in J.f, Fits s (row D j) (row m j) (row S j)

@[instance_reducible] def strip (P : ℕ → Plate p) : Plate (lamps p) :=
  fun i => (P i.1).cut i.2

variable (J s) (m : Year I → Marker) (D : Year I → Tokens) (t : ℕ → Stride M n)

local notation "T" => (Stride.flat t)
local notation "S" => station J s

/-- Transfer of the fee on a step. -/
def Sends (l : Fin n) (P Q : ℕ → Plate p) : Prop :=
  Ble S (lamps p) m
    (fun i => ((T).op l).push (strip P) i (D i) (D i ∪ (T).Y l i))
    (fun i => (strip Q).wr i (D i ∪ (T).Y l i) ((T).E i))

/-- Exactness on all layers. -/
def Pass (P Q : Vtx n → ℕ → Plate p) : Prop :=
  ∀ r, PIT.Small S (lamps p) m (fun i =>
    tooth (T).op (fun u => strip (P u)) (fun u => strip (Q u)) i (fun u => stop D T u i) r)

namespace Cruise

variable {J s m D t} {x : Qty} {l : Fin n}
variable (c : Cruise J s k v a A ε w b t)
include c

lemma inflate : Inflating s.U s.K := c.L.base.stock.inflating

lemma next (d : Dot J s m x D) (f : Ready J s m D ((T).Y l))
    (hx : s.F.White (x+w)) :
    Dot J s m (x+w) (fun i => D i ∪ (T).Y l i) := by
  filter_upwards [c.ok,d,f] with j h a b
  exact a.next c.L.base.toAdjusted h l b hx

lemma stop_dot (d : Dot J s m x D) (f : Ready J s m D (full (T).Y))
    (hx : ∀ u : Vtx n, s.F.White (x+ level u • w)) (u) :
    Dot J s m (x + level u • w) (stop D T u) := by
  filter_upwards [c.ok,d,f] with j h a b
  exact a.stop c.L.base.toAdjusted h b hx u

lemma stop_ready (f : Ready J s m D (full (T).Y)) {u} (e : u l = false) :
    Ready J s m (stop D T u) ((T).Y l) := by
  filter_upwards [c.ok,f] with j h a
  exact stop_fits h a e

lemma vp_sends (d : Dot J s m x D) (f : Ready J s m D ((T).Y l))
    {z : ℕ → ℚ} (hy : ∀ᶠ j in J.f, XP.Live s.F A x (z j)) (i) :
    Sends J s m D t l (fun j => v j (z j) i) (fun j => v j (z j + b) i) := by
  apply tends
  filter_upwards [c.vp,d,f,hy] with j g a f y
  exact g.pay y l i _ _ a.spot a.clear f

lemma vp_pass (d : Dot J s m x D) (f : Ready J s m D (full (T).Y))
    {z : ℕ → ℚ} (hy : ∀ u : Vtx n, ∀ᶠ j in J.f,
      XP.Live s.F A (x + level u • w) (z j + level u • b)) :
    Pass J s m D t (fun u j => v j (z j + level u • b) false)
      (fun u j => v j (z j + level u • b) true) := by
  intro r; apply tends
  filter_upwards [c.vp,d,f,eventually_all.mpr hy] with j g a f y
  exact g.cube x (z j) y _ _ a.spot a.clear f r

lemma stake (hx : s.F.White x) :
    ∃ D m, Dot J s m x D ∧ Ready J s m D (full (T).Y) := by
  have h := c.ok.mono fun _ g => Mate.sample c.L.base.toAdjusted g hx
  have : Nonempty (I → Marker) := by
    obtain ⟨_,_,m,-⟩ := h.exists
    exact ⟨m⟩
  obtain ⟨D,h⟩ := J.eventually_exists.mp h
  obtain ⟨m,h⟩ := J.eventually_exists.mp h
  exact ⟨fun i => D i.1 i.2, fun i => m i.1 i.2, eventually_and.mp h⟩

lemma verify
    (sends : ∀ {m D x y l}, Dot J s m x D → Ready J s m D ((T).Y l) →
      XP.Live s.F a x y → ∀ i,
      Sends J s m D t l (fun _ => k y i) (fun _ => k (y+b) i))
    (pass : ∀ {m D x y}, Dot J s m x D → Ready J s m D (full (T).Y) →
      (∀ u : Vtx n, XP.Live s.F a (x + level u • w) (y + level u • b)) →
      Pass J s m D t (fun u _ => k (y + level u • b) false)
        (fun u _ => k (y + level u • b) true)) :
    (T).Valid S w b ∧ Peer.One S (duplex s.F a k) (XP.head s.F a) w b (T).op := by
  refine ⟨valid c.inflate c.ok, fun _ _ y => XP.Live.add y c.live, ?_, ?_⟩
  · intro x y hy l i
    obtain ⟨D,m,d,f⟩ := c.stake (XP.Live.white hy)
    have a := mate c.inflate d
    have b : Ready J s m D ((T).Y l) := by
      filter_upwards [f] with j b using paid_fits (t := t j) b l
    exact ⟨_,_,a.spot,a.clear,fits b,sends d b hy i⟩
  · intro x y hy r
    have z : XP.Live s.F a x y := by
      simpa [level] using! hy (fun _ => false)
    obtain ⟨D,m,d,f⟩ := c.stake z.white
    have a := mate c.inflate d
    exact ⟨_,_,a.spot,a.clear,fits f,pass d f hy r⟩

end Cruise

end OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast
