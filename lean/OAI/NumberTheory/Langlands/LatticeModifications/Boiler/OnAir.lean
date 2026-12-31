module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Airwaves
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Ballad.Serenade

/-!
# Broadcast to hired players

One antenna, either receipt (solo or bank). Provisions:
* `tune` through **any** common positive aperture up to all
  the parameter apertures;
* a choice of the parameter sleeve base (a mark);
* the power threshold and loss both relative to the same upper
  budget, hence a convenient application also for a very small bank;
* `direct` already in the interior era.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open CategoryTheory.Langlands

open Mirror Filter Hum
open scoped Ac ENNReal
open Custodian (Books Wallet Register)

lemma vol_pos (d : ℕ) {m : ℝ} (hm : 0 < m) : 0 < vol d m := by
  unfold vol
  positivity

lemma vol_ratio (d : ℕ) (c : ℝ) {m : ℝ} (hm : 0 < m) :
    vol d c = vol d m * (c/m)^d := by
  rw [vol, vol, div_pow]
  field_simp

section
variable {I : Type} {U : UFrame I} {g : I → Gear}
  {b : Books g} {M : Type*} {W : Wallet U g M b}
variable {act : M → ℝ} {q : Cue M} {h : ℝ}

namespace Role
variable {K : Type} (x y : K → Role W act q h) (z : Role W act q h)

abbrev commit (j : K) := b.mul (x j).A (y j).A z.A

end Role
end

variable [Serre.Available.{0}]
variable {I : Type} {U : UFrame I} {g : I → Gear}
  {b : Books g} {M : Type*}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {sh : ℕ → S.QuakeShape} {r : Station I l sh} {v : Viewport U}

variable {O : BoxOffice C r v} {W : Wallet U g M b}
  {Z : Finset ℕ} {ok : Badges → Prop} {pic : O.Still M}
variable {T : Set Crystal.Tolerance} {act : M → ℝ} {q : Cue M} {h : ℝ}
variable {K : Type} [Fintype K] [Nonempty K]
  {x y : K → Role W act q h} {z : Role W act q h}

structure Request (r : Station I l sh) (Z : Finset ℕ) (T : Set Crystal.Tolerance)
    (x y : K → Role W act q h) (z : Role W act q h) (c m Λ e : ℝ) : Prop where
  dim : 0 < Fintype.card (S.Pegboard Z)
  tones : Crystal.Tunes T
  positive : 0 < e
  pos : 0 < m
  le : m ≤ c
  left (j) : (x j).radius ≤ c
  right (j) : m ≤ (y j).radius
  budget : q.budget * vol (Fintype.card (S.Pegboard Z)) m ≤ Λ
  full (j) :
    let d := Fintype.card (S.Pegboard Z)
    h * (q.budget * vol d (y j).radius - temp d T e * Λ) ≤ (y j).prize
  mix (j) : (x j).Mix (y j) z
  orientation :
    Fintype.card K = 1 ∧ (∀ j, BoxOffice.Dominates r U Z (x j).A z.A)
    ∨ (Boiler.pilot T e).N ≤ Fintype.card K ∧
      (∀ j, BoxOffice.Dominates r U Z (y j).A z.A) ∧
      BoxOffice.Diverse r U Z (fun j => (x j).A) ∧
      ∀ j, ∀ᶠ i in U.f, Role.commit x y z j i = turn (Role.commit y x z j) i

namespace Stage

variable
  {t : Transmitter O W Z ok pic} (s : Stage t T act q h)

local notation "ρ" => s.V.prodSnd U
local notation "d" => Fintype.card (S.Pegboard Z)

lemma prize_le {a} (ha : s.Hired a) :
    a.prize ≤ h * (q.budget * vol d a.radius) := by
  rw [← s.cost ha]
  exact ((s.song ha).cost_le (s.positive a) le_rfl).trans <|
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right s.budget (vol_pos _ (s.positive a)).le) s.pos.le

variable (hx : ∀ j, s.Hired (x j)) (hy : ∀ j, s.Hired (y j)) (hz : s.Hired z)

lemma chorus (mix : ∀ j, (x j).Mix (y j) z)
    (fast : ∀ j, BoxOffice.Dominates r U Z (x j).A z.A)
    (div : BoxOffice.Diverse r U Z (fun j => (y j).A))
    {p} (hp : p ∈ T) :
    Ballad.Chorus (fun j => s.song (hx j)) (fun j => s.song (hy j)) (s.song hz)
      (fun j => dub ρ (Role.commit x y z j)) p :=
  ⟨fun j => s.duet (hx j) (hy j) hz (mix j), s.fair.bank
    (fun j => s.eligible (x j)) (fun j => s.eligible (y j)) (s.eligible z)
    (fun j => (mix j).cat) fast div p hp⟩

variable {c m Λ e : ℝ} (rj : Request r Z T x y z c m Λ e)
include rj

lemma plays :
    Ballad.Plays (fun j => s.song (hx j)) (fun j => s.song (hy j)) (s.song hz)
      (fun j => dub ρ (Role.commit x y z j)) (pilot T e) := by
  have pt := (pilot_spec rj.tones rj.positive).1
  rcases rj.orientation with ⟨one,fast⟩ | ⟨many,fast,diff,eq⟩
  · refine Or.inl ⟨one, s.chorus hx hy hz rj.mix fast ?_ pt⟩
    intro i
    choose f hf using fun j => t.fast _ (s.eligible (y j)) i
    obtain ⟨_,u⟩ := Fintype.card_eq_one_iff.mp one
    exact ⟨f, fun {a b} _ => (u a).trans (u b).symm, hf⟩
  · have mix (j) : (y j).Mix (x j) z :=
      ⟨(rj.mix j).cat.symm, (add_comm ..).trans (rj.mix j).fees,
        (add_comm ..).trans (rj.mix j).cash⟩
    exact Or.inr ⟨many, _, s.chorus hy hx hz mix fast diff pt, fun j =>
      (ρ).tendsto.eventually (eq j)⟩

include hx hz
lemma tune (api : GiftAPI) {Q : ∀ j, Cut (dub ρ (b.v (y j).A))}
    (wear : ∀ j, (s.song (hy j)).Wears m (Q j)) :
    Gift (s.V.prod U) (fun j => dub ρ (Role.commit x y z j))
      (fun j => (s.song (hx j)).s)
      (fun j => (s.song (hy j)).loan (Q j)) (s.song hz).s
      (.ofReal (temp d T e * h * Λ)) (.ofReal (e*h*Λ*(c/m)^d)) := by
  have vp := (vol_pos d rj.pos).le
  have bud : s.w * vol d m ≤ Λ :=
    (mul_le_mul_of_nonneg_right s.budget vp).trans rj.budget
  have nn := (mul_nonneg s.nonneg vp).trans bud
  have ht := temp_pos d T e rj.positive
  have cp := rj.pos.trans_le rj.le
  have ratio := pow_nonneg (div_nonneg cp.le rj.pos.le) d
  by_cases lo : s.w * vol d m ≤ e * Λ
  · apply free_gift
    intro j
    refine (s.song (hx j)).edge_cost.trans_le ?_
    apply ENNReal.ofReal_le_ofReal
    refine ((s.song (hx j)).cost_le cp (rj.left j)).trans ?_
    rw [vol_ratio _ _ rj.pos, ← mul_assoc s.w, ← mul_assoc h]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left lo s.pos.le).trans_eq (by ring)) ratio
  let o : Order d := {
    pos := rj.dim
    e := e
    T := pilot T e
    small := (pilot_spec rj.tones rj.positive).2
    L := c+m
    h := h
    u := s.w
    b := m
    C := c
    width := s.pos
    unit := s.nonneg
    b_pos := rj.pos
    b_le := rj.le
    room := le_rfl
  }
  have threshold : 2 * (temp d T e * h * Λ) ≤ o.thresh := calc
    _ ≤ 2 * (allowance d o.T e * e / 4 * h * Λ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (temp_bounds rj.dim T e).2 s.pos.le) nn) (by norm_num)
    _ = allowance d o.T e * h * (e * Λ / 2) := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left ((half_le_self (mul_nonneg rj.positive.le nn)).trans
        (le_of_not_ge lo))
        (mul_nonneg (allowance_pos rj.dim _ rj.positive).le s.pos.le)
  refine (Ballad.gift api o (mul_nonneg (mul_nonneg ht.le s.pos.le) nn) rj.left ?_ wear
    (s.plays hx hy hz rj)).mono le_rfl (ENNReal.ofReal_le_ofReal ?_)
  · intro j
    refine le_trans (add_le_add
      ((s.song (hy j)).deficit_mono rj.pos (rj.right j)) le_rfl) ?_
    rw [(s.song (hy j)).weight_eq (show (s.song (hy j)).radius ≤ (y j).radius from le_rfl),
      s.cost]
    rw [two_mul] at threshold
    refine le_trans (add_le_add ?_ le_rfl) threshold
    rw [sub_le_comm]
    calc
      _ = h * (s.w * vol d (y j).radius - temp d T e * Λ) := by ring
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left (sub_le_sub
        (mul_le_mul_of_nonneg_right s.budget (vol_pos _ (s.positive _)).le)
        le_rfl) s.pos.le) (rj.full j)
  · change e*h*(s.w * vol d c) ≤ _
    rw [vol_ratio _ _ rj.pos, ← mul_assoc s.w, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bud
      (mul_nonneg rj.positive.le s.pos.le)) ratio

end Stage

namespace Request
variable {c m Λ e : ℝ} (rj : Request r Z T x y z c m Λ e)
local notation "d" => Fintype.card (S.Pegboard Z)
include rj

theorem direct (api : GiftAPI) (t : Transmitter O W Z ok pic) {times}
    (g : O.Gig Z T ok act pic q times) (hp : 0 < h) (ht : times h) :
    Gift U (Role.commit x y z) (fun j => (x j).sleeve)
      (fun j => (W (y j).A).band (y j).job.cap ⊥) z.sleeve
      (.ofReal (temp d T e * h * Λ)) (.ofReal (e*h*Λ*(c/m)^d)) := by
  obtain ⟨s,hs⟩ := Stage.host t g hp ht (Sum.elim x (Sum.elim y (fun _ : Unit => z)))
  have hx (j) : s.Hired (x j) := hs (Sum.inl j)
  have hy (j) : s.Hired (y j) := hs (Sum.inr (Sum.inl j))
  have hz : s.Hired z := hs (Sum.inr (Sum.inr ()))
  exact of_replay (s.V.prodSnd U) (s.tune hx hy hz rj api
    (Q := fun _ => ⊥) (fun j => (s.song (hy j)).wears_bot m))

end Request



lemma room {A f a times} (g : O.Gig Z T ok act pic q times)
    (hh : 0 < h) (he : q.plays A f a)
    (r : (W A).crate.Room (f+h • act)) :
    (W A).crate.Room f := by
  obtain ⟨_,t,u,p⟩ := r
  exact ⟨g.sound.nonneg he, t, u, fun i => le_trans
    (le_add_of_nonneg_right (mul_nonneg hh.le (g.active_range i).1)) (p i)⟩

def actLoop {A f a times} (g : O.Gig Z T ok act pic q times)
    (hh : 0 < h) (he : q.plays A f a)
    (r : (W A).crate.Room (f+h • act)) {c b}
    (top : (W A).Full f c) (bot : (W A).Full (f+h • act) b) :
    Loop (W A) f (f+h • act) h where
  le i := le_add_of_nonneg_right (mul_nonneg hh.le (g.active_range i).1)
  step i := add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left (g.active_range i).2 hh.le).trans_eq (mul_one _))
  room := room g hh he r
  room' := r
  cap := c
  base := b
  top := top
  bot := bot

theorem Broadcast.solos (api : GiftAPI) (bc : Broadcast O W Z ok pic) :
    Solos O W Z ok pic := by
  obtain ⟨t⟩ := bc
  intro hd T act q times ht g X Y L a f c m N h cat dom px py pz le hh time rx ry rz
    e Λ hp _ bud full A A' B D top bot hy hz
  obtain ⟨_,fy⟩ := t.fiscal _ (g.sound.ok_of py)
  obtain ⟨_,fz⟩ := t.fiscal _ (g.sound.ok_of pz)
  obtain ⟨_,hy'⟩ := fy.exists_full ry
  obtain ⟨_,hz'⟩ := fz.exists_full (room g hh pz rz)
  obtain ⟨_,b,p,d⟩ := room g hh px rx
  obtain ⟨_,v,n,l⟩ := room g hh py ry
  let x : Unit → Role W act q h := fun _ =>
    ⟨X,a,c,px,b,p.1,d,actLoop g hh px rx top bot⟩
  let y : Unit → Role W act q h := fun _ =>
    ⟨Y,f,m,py,v,n.1,l,actLoop g hh py ry hy hy'⟩
  let z : Role W act q h :=
    ⟨L,a+f,N,pz,b+v,add_nonneg p.1 n.1,fun i => add_le_add (d i) (l i),actLoop g hh pz rz hz' hz⟩
  have req : Request r Z T x y z c m Λ e := {
    dim := hd
    tones := ht
    positive := hp
    pos := g.sound.pos py
    le := le
    left := fun _ => le_rfl
    right := fun _ => le_rfl
    budget := bud
    full := fun _ => full
    mix := fun _ => ⟨cat,rfl,rfl⟩
    orientation := Or.inl ⟨by simp,fun _ => dom⟩
  }
  exact req.direct api t g hh time

omit [Serre.Available] in
theorem broadcast_from_api (api : GiftAPI) : BroadcastKit where
  solos := Broadcast.solos api

end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
