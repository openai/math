module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Hydra
public import OAI.NumberTheory.Langlands.LatticeModifications.Income
import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Yield
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-!
# Parity of ordinary bids

At paying terrain, any two winners are near (relative distance tends to
zero); and widening the bid without moving relatively far still wins.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation

open Tender Supply Filter _root_.Topology

variable {I : Type} {U : UFrame I}

section
variable {α : I → Type} [∀ i, Lattice (α i)] [∀ i, Ranked (α i)]
  {p q r : ∀ i, α i}

/-- Relative rank approximation and eventual positive volume. -/
structure Near (U : UFrame I) (p q : ∀ i, α i) : Prop where
  pos : ∀ᶠ i in U.f, 0 < rk (p i)
  close : Tendsto (fun i => rdist (p i) (q i) / rk (p i)) U.f (𝓝 0)

namespace Near

theorem small (h : Near U p q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, rdist (p i) (q i) ≤ ε * rk (p i) := by
  filter_upwards [h.pos, h.close.eventually (gt_mem_nhds he)] with i hi hj
    using ((div_lt_iff₀ hi).mp hj).le

theorem ratio (h : Near U p q) :
    Tendsto (fun i => rk (q i) / rk (p i)) U.f (𝓝 1) := by
  have dn := (tendsto_const_nhds (x := (1:ℝ))).sub h.close
  have up := (tendsto_const_nhds (x := (1:ℝ))).add h.close
  rw [sub_zero] at dn
  rw [add_zero] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' dn up ?_ ?_
  · filter_upwards [h.pos] with i hi
    have := (abs_le.mp (abs_rk_sub_le_rdist (p i) (q i))).2
    rw [← div_self hi.ne', ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hi.le
  · filter_upwards [h.pos] with i hi
    have := (abs_le.mp (abs_rk_sub_le_rdist (p i) (q i))).1
    rw [← div_self hi.ne', ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hi.le

theorem symm (h : Near U p q) : Near U q p where
  pos := by
    filter_upwards [h.pos, h.ratio.eventually (lt_mem_nhds zero_lt_one)] with i hi hj
    simpa using (lt_div_iff₀ hi).mp hj
  close := by
    have H := h.close.div h.ratio one_ne_zero
    rw [zero_div] at H
    refine H.congr' ?_
    filter_upwards [h.pos] with i hi
    rw [Pi.div_apply, div_div_div_cancel_right₀ hi.ne', rdist_comm]

private theorem narrow (h : Near U p q) (f : I → ℝ) (l : Tendsto f U.f (𝓝 0))
    (b : ∀ᶠ i in U.f, rdist (p i) (r i) / rk (p i) ≤ f i) :
    Near U p r :=
  ⟨h.pos, squeeze_zero' (h.pos.mono fun _ hi => div_nonneg (rdist_nonneg ..) hi.le) b l⟩

theorem trans (h : Near U p q) (g : Near U q r) : Near U p r := by
  have H := h.close.add (g.close.mul h.ratio)
  rw [zero_mul, add_zero] at H
  refine h.narrow _ H ?_
  filter_upwards [h.pos, g.pos] with i hi hj
  rw [div_mul_div_cancel₀ hj.ne', ← add_div]
  exact div_le_div_of_nonneg_right (rdist_triangle ..) hi.le

theorem sup (h : Near U p q) (g : Near U p r) :
    Near U p (fun i => q i ⊔ r i) := by
  have H := h.close.add g.close
  rw [add_zero] at H
  refine h.narrow _ H ?_
  filter_upwards [h.pos] with i hi
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hi.le
  have a := rdist_sup_add_rdist_inf (p i) (p i) (q i) (r i)
  rw [sup_idem] at a
  exact (le_add_of_nonneg_right (rdist_nonneg ..)).trans a

theorem hull [∀ i, OrderBot (α i)] {D : Type} {s : Finset D}
    (hne : s.Nonempty) {x : D → ∀ i, α i}
    (h : ∀ d ∈ s, Near U p (x d)) :
    Near U p (fun i => s.sup (fun d => x d i)) := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton d => simpa using h d (by simp)
  | cons d s _ hn ih =>
    simpa using (h d (by simp)).sup (ih (fun e he => h e (by simp [he])))

variable [∀ i, OrderBot (α i)]
  {m d : I → ℝ} {v : ℝ} {t : ∀ i, ℕ → Set (α i)}

theorem of_valid (hp : Ordinary.Valid U m d v t p) (hq : Ordinary.Valid U m d v t q)
    (hv : 0 < v) (lo : Ordinary.Lower U m d v t)
    (hd : ∀ᶠ i in U.f, 0 < d i) : Near U p q where
  pos := by
    filter_upwards [hd, (hp.tendsto lo hd).eventually (lt_mem_nhds hv)] with i hi hj
    simpa using (lt_div_iff₀ hi).mp hj
  close := by
    have H := (hp.tendsto_rdist hq lo hd).div (hp.tendsto lo hd) hv.ne'
    rw [zero_div] at H
    refine H.congr' ?_
    filter_upwards [hd] with i hi using div_div_div_cancel_right₀ hi.ne' _ _

theorem valid (h : Near U p q) (hp : Ordinary.Valid U m d v t p)
    (hle : ∀ᶠ i in U.f, p i ≤ q i) (lo : Ordinary.Lower U m d v t)
    (hd : ∀ᶠ i in U.f, 0 < d i) : Ordinary.Valid U m d v t q where
  hits := hp.hits.mono hle
  fits := by
    apply Ordinary.Fits.of_tendsto hd
    have H := h.ratio.mul (hp.tendsto lo hd)
    rw [one_mul] at H
    refine H.congr' ?_
    filter_upwards [h.pos] with i hi using div_mul_div_cancel₀ hi.ne'

end Near
end

section

variable {C : Ac.{0}} [Tensor C] {W X : WireSys C}
  {w : I → C.Obj} {p q : ∀ i, W.pred (w i)}

theorem Near.map_iff (e : W.Emb X) :
    Near U (fun i => e (p i)) (fun i => e (q i)) ↔ Near U p q := by
  constructor <;> rintro ⟨hp, hc⟩ <;> constructor <;>
    simp only [rdist, e.rk_app, e.gap_app] at * <;> assumption

theorem Near.map (h : Near U p q) (e : W.Emb X) :
    Near U (fun i => e (p i)) (fun i => e (q i)) :=
  (Near.map_iff e).mpr h

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] {W : WireSys B.N}

namespace Row

structure Backs (x : Row S W) (f : Face) : Prop where
  income : x.o.Income x.l
  fits : Terrain.Fits f x.t

namespace Backs

variable {x : Row S W} {f : Face} (h : Backs x f)
  {A : Badges} {z : I → Badge → ℕ}
  {p q : Bid S (fun _ : I => W) (lot A z)}
include h

theorem climate : Terrain.Climate U f (fun _ => x.t) x.t :=
  h.fits.legal.climate (.of_forall fun _ => rfl)

theorem prize_iff (rate : Rate U f A z) :
    x.Wins U A z p ↔ Terrain.Prize x.o (fun _ => x.t) x.t U z A (fun i => x.turn (p i)) :=
  Terrain.pass_iff x.o (h.climate.valid rate.toOn) _

theorem harvest_pos (ha : A.face ⊆ f) : 0 < x.t.sched.harvest A :=
  Schedule.Strict.harvest_pos (p := x.o.p) (ord := fun s => (x.y s).order)
    (fun b hb => h.fits.legal.chamber b.col (ha (Finset.mem_image_of_mem _ hb)))

theorem paid (rate : Rate U f A z) :
    Terrain.Paid x.o (fun _ => x.t) x.t U z A := by
  have ne : A.slots.Nonempty := Finset.card_pos.mp (by rw [rate.single]; decide)
  have lunch := h.income h.climate h.fits rate.toOn (Finset.image_nonempty.mp ne)
  exact lunch.paid rate.single

theorem near (rate : Rate U f A z) (hp : x.Wins U A z p)
    (hq : x.Wins U A z q) : Near U p q := by
  rw [h.prize_iff rate, Terrain.prize_iff] at hp hq
  have lo := ((Terrain.paid_iff _).mp (h.paid rate)).2
  exact (Near.map_iff x.turn).mp
    (Near.of_valid hp hq (h.harvest_pos rate.face) lo (.of_forall fun _ => Terrain.unit_pos ..))

theorem widen (rate : Rate U f A z) (hp : x.Wins U A z p)
    (hle : ∀ᶠ i in U.f, p i ≤ q i) (near : Near U p q) : x.Wins U A z q := by
  rw [h.prize_iff rate, Terrain.prize_iff] at hp ⊢
  have lo := ((Terrain.paid_iff _).mp (h.paid rate)).2
  exact (near.map x.turn).valid hp
    (hle.mono fun _ hi => (x.turn.app_le_app).mpr hi) lo
    (.of_forall fun _ => Terrain.unit_pos ..)

end Backs
end Row
end OAI.NumberTheory.Langlands.LatticeModifications.Legation
