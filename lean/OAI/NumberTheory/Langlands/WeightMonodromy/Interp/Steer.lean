module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Trial
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Pilot
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Kiosk

/-! Sweep: steering the pilot on arithmetic drives. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open GaloisReciprocity Tiles Logic.Langlands.Pulse Sweep Real Veil

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
variable {X : Input p} {r K : ℝ} {n : ℕ}

def pilot (d : Drive X) (c : Cartridge X d.m) : Pilot c.L d.a where
  C := c.C
  Core := d.Core
  lo := c.pix .low
  hi := c.pix .high
  v b i := d.port (c.line .low b i)
  f b t j := d.phase t (c.line .high b j)

variable [EN.PredictionResults]

lemma Trial.steers [Scope] [Clock] {T : ∀ [Tick], ℝ}
    {d : ∀ [Tick], Drive X}
    {c : ∀ [Tick], Cartridge X d.m} (h : Trial T r K n d c) :
    Steers T (pfrac p) X.s (pilot d c) where
  toGround := h.ground
  test := h.tested
  limit := h.gap
  climate := h.climate
  get {b} _ := by
    pulse
    intro i j
    funext u
    exact (d.port_get (c.line .low b i) u).trans (d.port_get (c.line .low b j) u).symm
  hide hb := h.send_low (h.ground.bench hb).1
  ask {_} hb {θ} hp := (h.send_high (t := θ) (h.ground.bench hb).2 hp).cheap
  forwards {b e} hb he {q} hq {t} hp := by
    pulse [hb.good,he.good,hq,h.ground.good,h.ok,hp] with B E Q g v a
    intro i j area
    exact d.forwards (c.line .low b i) (c.line .high e j) (X.a q 1)
      (v.line_pair B E (elev := shot .low q) rfl ((v.good q).mp (g q Q).1) area) a

omit [EN.PredictionResults] in
lemma Drive.budget_core (d : Drive X) (h : d.a.depth ≤ r*d.a.size) :
    log (Nat.card d.Core) + 2*d.a.depth ≤ (X.budget r + 2*r)*d.a.size := by
  rw [add_mul,mul_assoc]
  refine add_le_add ?_ (by gcongr)
  have e : log (Nat.card d.Core) ≤ log (Nat.card d.Board) := by
    rw [Board,Label,log_prod d.Core]
    apply le_add_of_nonneg_right
    exact log_nonneg (by exact_mod_cast Nat.card_pos)
  have pos : 0 ≤ d.a.size := by linarith [d.half_size]
  refine e.trans ?_
  convert mul_le_mul_of_nonneg_right (d.budget h) pos using 1
  rw [mul_right_comm,temp_scale d.valid,one_mul]

public theorem wideTrial [Helm] : WideTrial := by
  intro p _ X r _
  obtain ⟨N,hN⟩ := exists_nat_gt (max (4*(X.budget r + 2*r)) 2)
  obtain ⟨gt,h⟩ := max_lt_iff.mp hN
  have k : 2 ≤ N := by exact_mod_cast h.le
  let : NeZero N := ⟨by omega⟩
  refine ⟨N,inferInstance,k,?_⟩
  intro _ _ T K n d c h b
  obtain ⟨e,dim⟩ := Helm.pilot h.steers
  refine ⟨_,e,fun l => not_le_of_gt gt (dim ?_ l)⟩
  pulse [h.depth_size] with s
  exact d.budget_core s

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
