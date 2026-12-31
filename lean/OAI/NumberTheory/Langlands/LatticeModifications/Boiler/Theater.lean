module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Carriage
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Chandelier
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Rink

/-!
# Theater in a unary sector

Book all the words of ray shape, with exact prize and aperture.
Base words and base plus up to two grains will be used as the fast
dancers with common meter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open CategoryTheory.Langlands
open Filter Supply Vacuum Dust Kiln Custodian
open Mirror (Gear)
open Pillar (Orchard)
open scoped Ac

structure Shine (H : Shelf) (j : ℕ) (L : Face) (A : Badges) (w : ℝ) : Prop where
  unary : H.Unary j A
  pos : 0 < w
  shape : Vacuum.width A = ray L w

section

variable {H : Shelf} {j : ℕ} {L : Face} {A B : Badges} {w z : ℝ}

lemma unary (ha : H.Unary j A) (hb : H.Unary j B) : H.Unary j (A ∪ B) :=
  ⟨Finset.union_subset ha.sub hb.sub, ha.active, by
    rw [Badges.slots,Finset.image_union]
    exact (congrArg₂ _ ha.slots hb.slots).trans (Finset.union_idempotent _)⟩

lemma Shine.add (ha : Shine H j L A w) (hb : Shine H j L B z) (d : Disjoint A B) :
    Shine H j L (A ∪ B) (w+z) := by
  refine ⟨Boiler.unary ha.unary hb.unary, add_pos ha.pos hb.pos, ?_⟩
  have eq : Vacuum.width (A ∪ B) = Vacuum.width A + Vacuum.width B :=
    funext fun _ => (congrArg ((↑) : ℚ → ℝ) (Finset.sum_union d)).trans (Rat.cast_add ..)
  rw [eq,ha.shape,hb.shape]
  funext i
  by_cases h : i ∈ L <;> simp [ray,h]

lemma width_zero {i} (h : i ∉ A.face) : Vacuum.width A i = 0 := by
  rw [Vacuum.width,Badges.width,Finset.sum_eq_zero,Rat.cast_zero]
  exact fun _ hb => ite_eq_right fun e => h (Finset.mem_image.mpr ⟨_,hb,e⟩)

lemma Shine.sub (ha : Shine H j L A w) : L ⊆ H.inventory.face := by
  intro i hi
  by_contra h
  have e := width_zero (A := A) (fun m => h (Finset.image_subset_image ha.unary.sub m))
  rw [ha.shape,ray,ite_eq_left hi] at e
  exact ha.pos.ne' e

lemma shine_base {c k} (fee : Strings.Fee H j L c w k) : Shine H j L c.A w :=
  ⟨fee.base, (Strings.Tuning.Warm.debt_nn (t := k) fee.grain_pos).trans_lt fee.surplus,
    fee.width_base⟩

lemma Shine.ok (ha : Shine H j L A w) : Allowed H.inventory {j} A :=
  .unary ha.unary

end

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {sh : ℕ → S.QuakeShape} {r : Station I l sh}
variable [Serre.Available.{0}] {v : Viewport U}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
variable {O : BoxOffice C r v}
variable {M : Manometer} {T : Guides} {d : ℕ} {H : Shelf} {vol : Volume}
  {rate : I → RateCard}
variable {b : Books g}
variable {j : ℕ} {L : Face} {c : Cell Badge} {a : ℝ} {k : Strings.Tuning}

local notation "ι" => S.Pegboard (singleton j)
local notation "n" => Fintype.card (S.Pegboard (singleton j))
local notation "ok" => Allowed H.inventory (singleton j)


section
structure Theater (M : Manometer) (T : Guides) (d : ℕ) (H : Shelf) (vol : Volume)
    (rate : I → RateCard) (O : BoxOffice C r v) (b : Books g)
    (j : ℕ) (L : Face) (c : Cell Badge) (a : ℝ) (k : Strings.Tuning) where
  fee : Strings.Fee H j L c a k
  tunes : Tuned T
  dim : 0 < d
  on : ∀ᶠ i in U.f, (g i).On
  dom {A B D} : Allowed H.inventory {j} D → CatWords A B D → H.Lags B A →
    BoxOffice.Dominates r U {j} A D
  tick : Tick U g
  σ : Type
  P : Orchard σ
  x : Badges → σ → ℝ
  W : Wallet U g P.S b
  pic : O.Still P.S
  s : Sector M T d H vol rate O {j} P x W pic
  amp : Transmitter O W {j} (Allowed H.inventory {j}) pic
  y : σ → ℝ
  live : P.Live y 0
  range : P.gross y ∈ Set.Icc M.gem (M.ceiling 1)
  cost (w) : 0 < w → curve vol j L w = P.gross y * w^d
  radius (A) : H.Unary j A →
    (∀ w, 0 < w → Vacuum.width A = ray L w → x A = w • y) ∧
    (∀ R, 0 < R → Vacuum.width A ≤ ray L R → P.weak ((R+1) • y - x A) 0)
end

lemma Furnace.theater {m} (f : Furnace (g := g) M T d H vol rate O m)
    (tunes : Tuned T) (dim : 0 < d) (fee : Strings.Fee H j L c a k) :
    Nonempty (Theater M T d H vol rate O (fun i => (m i).b) j L c a k) := by
  have h := shine_base fee
  obtain ⟨_,_,_,_,_,s,_⟩ := f.in_sector h.ok
  obtain ⟨y,i,j,u,e⟩ := s.fits.ray rfl fee.base.active L h.sub fee.slots
  obtain ⟨amp⟩ := s.broadcast
  obtain ⟨t⟩ := tick f.width
  exact ⟨⟨fee,tunes,dim,f.year.mono (fun _ h => h.gear),
    fun a g h => f.dominates a g h,t,_,_,_,_,_,s,amp,y,i,j,u,e⟩⟩

namespace Theater
variable (t : Theater M T d H vol rate O b j L c a k)
local notation "shine" => Shine H j L


abbrev cue := t.P.cue ok t.x t.y 0
abbrev Part := Role t.W 1 t.cue t.tick.h

include t

lemma base : shine c.A a := shine_base t.fee

lemma grain {A} (h : A ∈ c.G) : shine A (k.width A) :=
  ⟨t.fee.each A h,t.fee.grain_pos _ h,t.fee.width_grains A h⟩

lemma curve_law : (Scale.dial M d T).CurveLaw (curve vol j L) :=
  ⟨_,M.gem_pos.le.trans t.range.1,t.range.2,d,le_rfl,t.cost⟩

lemma degree : t.P.dim = d := by rw [t.s.fits.dim]; simp

lemma many : 0 < n := (t.s.peg.trans t.degree).symm ▸ t.dim

lemma budget (w) : t.cue.budget * Hum.vol n w = t.P.gross t.y * w ^ d := by
  rw [t.s.budget,t.degree]

lemma money : 0 < t.cue.budget := by
  have h := t.budget 1
  rw [one_pow,mul_one] at h
  exact pos_of_mul_pos_left ((M.gem_pos.trans_le t.range.1).trans_eq h.symm)
    (vol_pos _ one_pos).le

variable {A : Badges} {w : ℝ}

lemma shape (ha : shine A w) : t.x A = w • t.y :=
  (t.radius _ ha.unary).1 _ ha.pos ha.shape

def star (ha : shine A w) : t.Part :=
  (t.s.gauge ha.ok).plain t.tick ⟨ha.ok,.zero,le_rfl,ha.pos,by
    rw [t.shape ha,sub_self,smul_zero,sub_zero]
    exact t.s.sound.weak_zero⟩

lemma full (ha : shine A w) :
    (t.star ha).prize = t.tick.h * (t.cue.budget * Hum.vol n w) := by
  have paid : t.P.gross (t.x A) = curve vol j L w :=
    (t.s.fits.unary rfl _ ha.unary).trans (by rw [ha.shape]; rfl)
  rw [t.budget,← t.cost w ha.pos,← paid]
  exact t.s.prize _ ha.ok (t.s.free_live ha.ok)

/-- House stage with a full complement of stars. -/
structure Night where
  stage : Stage t.amp (T (Fintype.card (S.Pegboard {j}))) 1 t.cue t.tick.h
  hires {A : Badges} {w : ℝ} (h : Shine H j L A w) : stage.Hired (t.star h)

lemma book {K : Type} [Finite K] (extra : K → t.Part) :
    ∃ N : t.Night, ∀ l, N.stage.Hired (extra l) := by
  have ne : L.Nonempty := Finset.image_nonempty.mp
    (show L.slots.Nonempty by rw [t.fee.slots]; exact Finset.singleton_nonempty _)
  obtain ⟨z,hz⟩ := ne
  let B := {x : Badges × ℝ // shine x.1 x.2}
  have : Finite B := by
    let i : B → ↥(H.inventory.powerset) := fun x =>
      ⟨_,Finset.mem_powerset.mpr x.property.unary.sub⟩
    refine Finite.of_injective i ?_
    intro x y he
    have eq : x.val.1 = y.val.1 := congrArg Subtype.val he
    refine Subtype.ext (Prod.ext eq ?_)
    have e := congrArg Vacuum.width eq
    rw [x.property.shape, y.property.shape] at e
    simpa [ray,hz] using congrFun e z
  obtain ⟨s,h⟩ := Stage.host t.amp (t.s.concerts t.y 0 t.live) t.tick.pulse.pos trivial
    (Sum.elim extra (fun x : B => t.star x.property))
  exact ⟨⟨s,fun ha => h (.inr ⟨(_, _),ha⟩)⟩, fun l => h (.inl l)⟩

lemma night : Nonempty t.Night :=
  let ⟨N,_⟩ := t.book (fun x : Empty => x.elim)
  ⟨N⟩

variable {t}

lemma Night.lit (N : t.Night) (h : Shine H j L A w) : N.stage.Lit (t.star h) :=
  ⟨t.many,N.hires h,rfl,t.money,t.full h⟩

end Theater
end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
