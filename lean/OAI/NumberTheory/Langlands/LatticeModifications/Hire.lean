module

public import OAI.NumberTheory.Langlands.LatticeModifications.Acting
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceDawn
import OAI.NumberTheory.Langlands.LatticeModifications.Spark.Morning.Trust
import OAI.NumberTheory.Langlands.LatticeModifications.Palettes

/-! # Hiring in a region -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Mirror Custodian Boiler Pillar

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}
  {H : Fleet R p} {fit : l.Quake → Prop} [Serre.Available.{0}]

variable {P : Legend.Patch l} {T : Crystal.Tuning}

abbrev Crystal.Tuning.temp (T : Crystal.Tuning) (n : ℕ) := Boiler.temp n (T.list n)

abbrev Crystal.Tuning.suit (T : Crystal.Tuning) (d : ℕ) (Z : Finset ℕ) :=
  T.temp (d * Z.card)

namespace Ride

variable {d : Ride H fit} {g : d.I → Gear} {b : Books g}
  {k : d.Train g b} (u : Rise k) (pl : Spark.Plugged d.q k d.U d.mask)
  {Z : Finset ℕ} {σ : Type} {L : Legend l d.y Z σ}

include u pl in
lemma Rise.recording (L : Legend l d.y Z σ) :
    d.Recording k (Z := Z) (fun _ _ => L.loc) (wallet k L) (d.still L) where
  rise := u
  plugged := pl
  payer _ _ := rfl
  photo _ _ _ v := d.still_eq L v _

namespace Welcome

variable [BroadcastKit.{1}] [ServiceKit.{1}]

include u pl

private lemma warm (wd : 0 < S.clock.totalDim) (hl : L.Honest) (wel : d.Welcome L T)
    {s : Shelves g} (stock : ∀ᶠ i in d.U.f, Stock (s i))
    {A B C} (oa : d.ok Z A) (ob : d.ok Z B) (oc : d.ok Z C) (cat : CatWords A B C)
    (lag : Terrain.Behind d.U d.z B A) :
    (wallet k L A).Warm L.O (wallet k L B) (wallet k L C) s (T.temp L.O.dim)
      (L.width d.t A) (L.width d.t B) (b.mul A B C) := by
  refine Register.warm_of_griddle (temp_pos _ _) hl.no_credit
    (Spark.Solvent.fiscal u.solvent L hl oa) (Spark.Solvent.fiscal u.solvent L hl ob)
    ⟨_,u.morning.wallet_blend L oa ob oc cat⟩ ?_
  intro a c m h va lc ml weak hp _ ra rc rz
  have gig := wel.gigs ⟨B,ob⟩ _ _ lc
  let q := L.O.cue (d.ok Z) (L.width d.t) (L.width d.t B) c
  have ma : 0 < m := zero_lt_one.trans_le ml
  have x : q.plays A a m := ⟨oa,va,va.nonneg hl.no_credit,ma,weak⟩
  have y : q.plays B c 1 := gig.sound.hit ⟨ob,lc.valid,lc.valid.nonneg hl.no_credit,
    one_pos,one_smul _ _,one_smul _ _⟩
  have z : q.plays C (a+c) (m+1) := by
    have v := va.add lc.valid
    refine ⟨oc,v,v.nonneg hl.no_credit,by positivity,?_⟩
    rw [L.width_cat _ cat]
    simpa only [add_smul,one_smul,add_sub_add_right_eq_sub] using weak
  have eq (r : L.O.Fee) : addC r h = r + h • 1 := by ext; simp [addC]
  have budget : L.O.gross (L.width d.t B) = q.budget / L.O.dim.factorial :=
    (mul_div_cancel_right₀ _ (by positivity)).symm
  rw [eq] at ra rc rz
  rw [eq,eq,eq,budget]
  refine (u.recording pl L).griddle stock _ ?_ ?_ (T.tunes L.O.dim) gig hp trivial
    cat lag x y z ml ra rc rz
  · unfold FieldSetup.Pegboard
    rw [hl.dim, Fintype.card_prod, Fintype.card_coe, ClockData.card_osc, Nat.mul_comm]
  · rw [hl.dim,← oa.slots]
    exact Nat.mul_pos wd (Finset.card_pos.mpr (oa.ne.image _))

lemma trusted (wd : 0 < S.clock.totalDim) (hl : L.Honest) (wel : d.Welcome L T)
    {s : Shelves g} (stock : ∀ᶠ i in d.U.f, Spark.Equipped (s i)) :
    (wallet k L).Trusted L.O s (T.temp L.O.dim) (L.width d.t) (d.ok Z)
      (Terrain.Behind d.U d.z) :=
  u.morning.trust u.solvent hl stock (fun _ e => u.fiscal hl e (wel.fare e)) (temp_pos _ _)
    (fun _ _ _ => warm u pl wd hl wel (stock.mono fun _ h => h.toStock))

end Welcome
end Ride

namespace Fleet

variable [BroadcastKit.{1}] [ServiceKit.{1}]

private lemma results (wd : 0 < S.clock.totalDim)
    {d : Ride H fit} {g : d.I → Gear} {b : Books g}
    {k : d.Train g b} (u : Ride.Rise k) (e : d.Housed P T) :
    Spark.Results k d.U d.T d.t (H.ore S) d.mask P (Spark.Plugged d.q k d.U d.mask)
      (T.suit S.clock.totalDim) where
  solvent := u.solvent
  income L op _ a := u.fiscal op.honest a ((e L op).fare a)
  hires pl s stock _ _ L op := by
    rw [Crystal.Tuning.suit,← op.honest.dim]
    exact (e L op).trusted u pl wd op.honest stock

lemma Awake.employer (e : H.Awake fit P T) (wd : 0 < S.clock.totalDim) :
    H.Employer fit P (T.suit S.clock.totalDim) := by
  intro y I C _ _ _ _ _ _ _ _ _ U _ V f T t z g b mask k fits mem m
  let d := Ride.start fit m.climate fits m.valid mem g
  exact results (d := d) (k := k) wd ⟨e.base d,Ride.start_allows ..,m⟩ (e.housed d)

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications
