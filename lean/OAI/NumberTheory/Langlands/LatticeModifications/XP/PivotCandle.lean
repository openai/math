module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Pivot
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Lit
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof.Relay

/-!
# Wedge candle transfer

* Restrict a yaw coordinate and candles to an XP wedge.
* Relay from rows of vertical plates via pivot.

This is to fund the rays on a fixed course and the horizontal station
together; the issue is authorizing the very fine subdivisions on
row-forged grid retakes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Keel Filter

variable {I : Type} {M : Machine I} {p : Lamps M} {s : Station I}

section

variable {D ι : Type} [AddCommGroup D]

/-- Plate fees viewed just along the selected direction. -/
@[instance_reducible]
def aimed (F : Supply.Face) (A : ℚ) (L : ℚ →+ D) (d : Duplex p D) :=
  along F A (fun t => d.cut (L t))

structure AimsAt (F : Supply.Face) (A : ℚ) (L : ℚ →+ D) (h : Heading D ι) : Prop where
  eff {y : ℚ} : 0 ≤ y → h.eff (L y)
  live {x c} : Live F A x c → h.live x (L c)

namespace AimsAt

variable {A : ℚ} {L : ℚ →+ D} {d : Duplex p D} {h : Heading D ι}

lemma rates (g : AimsAt s.F A L h) (r : d.Rates s h) :
    (aimed s.F A L d).Rates s (head s.F A) where
  white := Live.white
  zone := id
  low u := r.low (r.zone (g.live u))
  anti u v e := r.anti (r.zone (g.live u)) (r.zone (g.live v))
    (by rw [Heading.relax, ← map_sub]; exact g.eff e)
  kill u := r.kill (g.live u)
  bounded u := r.bounded (g.live u)

variable {x : Qty} {c : ℚ}

lemma runs (g : AimsAt s.F A L h) (r : d.Rates s h)
    (l : Live s.F A x c)
    {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M} {f : ∀ j, Op (Y j) E}
    (z : RunsFee s s.Open d h x (L c) f) :
    RunsFee s s.Open (aimed s.F A L d) (head s.F A) x c f where
  raises _ _ t := Live.add t l
  pay {y b} t j a := by
    change SignedPay _ _ _ (d.cut (L b) a) (d.cut (L (b+c)) a) _
    rw [map_add]
    exact z.pay (r.zone (g.live t)) j a
  cube y b v := by
    change SignedKS s s.Open y (fun v => d.hi (L (b + _ • c)))
      (fun v => d.lo (L (b + _ • c))) f
    simp only [map_add, map_nsmul]
    apply z.cube
    intro i
    simpa only [map_add, map_nsmul] using g.live (v i)

variable {θ : ℚ →+ Entry I D} {a : Forge M}

/-- The ray equation. -/
def aligned (θ : ℚ →+ Entry I D) (L : ℚ →+ D) (x : Qty) (c : ℚ) :=
  ∀ t, θ t = ⟨t • x,fun _ => t • x,L (t * c)⟩

lemma candle (g : AimsAt s.F A L h) (r : d.Rates s h)
    (l : Live s.F A x c) (ray : aligned θ L x c)
    {R k} (z : a.Candle s d h θ R k) :
    a.Candle s (aimed s.F A L d) (head s.F A) (pace x c) R k := by
  intro t ht Y E f setup est
  have sy : Schedule.SetUp s (θ t) Y E := by
    rw [ray]
    exact ⟨setup.nonneg,setup.approaches,setup.disj,setup.pay,setup.rank,setup.usage⟩
  obtain ⟨q,run⟩ := z t ht f sy est
  rw [ray] at run
  exact ⟨q, g.runs r (l.scale ht) run⟩

lemma candles (g : AimsAt s.F A L h) (r : d.Rates s h)
    (l : Live s.F A x c) (ray : aligned θ L x c)
    (z : a.Candles s d h θ) :
    a.Candles s (aimed s.F A L d) (head s.F A) (pace x c) := by
  intro R hR
  obtain ⟨k,hk,e⟩ := z R hR
  exact ⟨k,hk,fun v u h => g.candle r l ray (e v u h)⟩

end AimsAt

end

open Course

variable {J : UFrame ℕ} {k : ℚ → Bool → Plate p} {v : ℕ → ℚ → Bool → Plate p}
  {a A : ℚ} {ε : ℕ → ℚ} {x : Qty} {c : ℚ}

/-- If pivot and peer are available, fee tests relay from the vertical
rows restricted to a larger wedge. -/
lemma relay [PivotLaw] (L : Laminate J s k v a A ε)
    (peer : (duplex s.F a k).Peer (station J s) (head s.F a))
    (trim : s.trim = RoleSpare s.U) (live : Live s.F a x c) :
    (Woof.sigma J (fun _ => s.U)).Relays (station J s) (pace x c)
      (duplex s.F a k) (head s.F a) (fun j => along s.F A (v j))
      (fun _ => head s.F A) := by
  intro t ht n Y E f setup q row
  let w := Woof.sigma J (fun _ => s.U)
  have e (j) : w.station (station J s) j = s := by
    change {s with trim := RoleSpare s.U} = s
    rw [← trim]
  let moves (j) : Stride M n :=
    ⟨fun _ => t • x, w.battery E j,w.words Y j,w.steps f j⟩
  apply (peer.runs f setup q).mpr
  refine (PivotLaw.pivot L (live.scale ht) moves ?_ ?_).2
  · filter_upwards [row] with j hj
    dsimp only at hj
    rw [e j] at hj
    exact ⟨hj.1,hj.2.1⟩
  · filter_upwards [row] with j hj
    dsimp only at hj
    rw [e j] at hj
    exact hj.2.2

end OAI.NumberTheory.Langlands.LatticeModifications.XP
