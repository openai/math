module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Boarding

/-! # One fare on a displayed day -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter _root_.Topology Set Custodian PIT Supply
variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K} {q : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope q} {y : ℕ → S.QuakeShape}
  {s : Spire l}
  {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {b : Books h.gears}
  {r : PIT.Station I} {D : Deck r.U} {z : Booklet h b s.Pair}
  {H : Fleet R q} {t : Terrain l y} {P : Parade H t b}
  {i : I} {A : Badges}


structure Passenger (P : Parade H t b) (r : PIT.Station I) (D : Deck r.U)
    (z : Booklet h b s.Pair) (i) (A : Badges) : Prop where
  base : Bases H l
  showDay : P.Display r D z
  today : P.Day D i
  paying : ok r D i A

lemma Parade.Display.passengers (d : P.Display r D z) (base : Bases H l) :
    ∀ᶠ i in r.U.f, ∀ A, ok r D i A → Passenger P r D z i A :=
  d.ready.days.mono fun _ day _ pay => ⟨base,d,day,pay⟩

namespace Passenger
variable (x : Passenger P r D z i A)

abbrev bus := x.today.ride
abbrev train := x.today.train

lemma listed : Spark.Listed x.bus.mask s.slots A := x.showDay.prints.listed x.paying

lemma valid : x.bus.box.valid A := (x.base _).valid A x.listed.sub

abbrev shelfFace := x.bus.box.surface A x.valid

abbrev home := x.bus.r.Home x.bus.U A

lemma shelf : x.shelfFace.Shelf x.home (t.sched.harvest A) :=
  (x.base _).shelf A x.listed.sub

abbrev site : ∀ j, x.bus.r.poses A j → s.Pair :=
  fun _ => x.showDay.stays.both x.listed.slots

abbrev sign := x.bus.headline x.site

abbrev roof := x.bus.poster x.site x.valid

lemma ledger : reg D z i A = x.bus.journal x.site x.train :=
  x.showDay.prints.reg_day x.today x.paying

variable {f g : s.Pair → ℝ}

lemma prints (hf : (reg D z i A).crate.Room f) :
    x.bus.Prints x.site x.train x.valid f :=
  (x.today.rise x.base).prints x.listed.sub x.listed.ne (x.ledger ▸ hf)

lemma forms (hf : (reg D z i A).crate.Room f) :
    x.shelfFace.Forms (x.roof f) x.home (x.sign f) :=
  (x.prints hf).forms

lemma value (hf : (reg D z i A).crate.Room f) :
    (reg D z i A).crate.value f = rk (x.roof f) :=
  (congrArg (fun p => p.crate.value f) x.ledger).trans (x.prints hf).value

lemma tendsto_sign (hf : (reg D z i A).crate.Room f) (w) :
    Tendsto (fun u => f (x.site u.1 u.2)) w.f (𝓝 (x.sign f w)) :=
  let ⟨pf,_,_,b⟩ := hf
  x.bus.tendsto_headline _ pf b w

omit [GenericKit] [VelocityKit] [Serre.Available] in
private theorem tail_of_shelf {X : Type*} [TopologicalSpace X] {E : Type*}
    [Lattice E] [Ranked E] [Lowers E] [OrderBot E]
    {P : Surface X E} {D : Set X} {w c : ℝ} {fee : X → ℝ} {a : E}
    (s : P.Shelf D w) (f : P.Forms a D fee) (b : ∀ x, fee x ≤ c) (hc : 0 ≤ c) :
    TailLE a ⊥ w := by
  intro t ht
  let hi := s.forms (c+t)
  refine (clip_mono_left (f.mono hi fun x _ => le_add_of_le_of_nonneg (b x) ht.le) _ _).trans ?_
  have eq := (hi.lower ht.le).eq
    ((s.forms c).congr (fun _ _ => (add_sub_cancel_right c t).symm))
  rw [clip,eq,gap,gap,inf_bot_eq,inf_bot_eq,s.height (add_nonneg hc ht.le),s.height hc]
  exact le_of_eq (by ring)

lemma tail (hf : (reg D z i A).crate.Room f) :
    TailLE (x.roof f) ⊥ (t.sched.harvest A) :=
  let ⟨_,_,d,b⟩ := hf
  tail_of_shelf x.shelf (x.forms hf)
    (fun w => le_of_tendsto (x.tendsto_sign hf w) (.of_forall fun _ => b _)) d.1

lemma gain_le_gap (hf : (reg D z i A).crate.Room f) (hg : (reg D z i A).crate.Room g) :
    (reg D z i A).gain f g ≤ gap (x.roof g) (x.roof f) := by
  rw [Register.gain,x.value hf,x.value hg]
  exact sub_le_sub_left (rk_mono inf_le_right) _

variable (hf : (reg D z i A).crate.Room f) (hg : (reg D z i A).crate.Room g)
include hf hg

lemma roof_sup (hs : (reg D z i A).crate.Room (f ⊔ g)) :
    x.roof (f ⊔ g) = x.roof f ⊔ x.roof g :=
  ((x.forms hs).congr (fun w _ => tendsto_nhds_unique (x.tendsto_sign hs w)
    ((x.tendsto_sign hf w).max (x.tendsto_sign hg w)))).eq ((x.forms hf).max (x.forms hg))

lemma lower_roof {c} (hc : 0 ≤ c) (le : ∀ a, g a ≤ f a + c) :
    lower c (x.roof g) ≤ x.roof f := by
  apply ((x.forms hg).lower hc).mono (x.forms hf)
  exact fun w _ => sub_le_iff_le_add.mpr
    (le_of_tendsto_of_tendsto' (x.tendsto_sign hg w) ((x.tendsto_sign hf w).add_const c)
      (fun _ => le _))

lemma gain_le {c b} (hc : 0 ≤ c) (le : ∀ a, g a ≤ f a + c)
    (tail : TailLE (x.roof g) (x.roof f) b) :
    (reg D z i A).gain f g ≤ c * b :=
  (x.gain_le_gap hf hg).trans (tail.gap_le hc (x.lower_roof hf hg hc le))

end Passenger
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
