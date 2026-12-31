module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Kitchen
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Sprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GearUp
import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Forecast
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Cruise.Trip

/-!
# Heating for literal arities

At a Plate with a Kitchen: era menus. Use Soot's year recipe
at each year and then apply Soot oven licences to the very choice
of that recipe across the era.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open scoped Ac
open Supply Vacuum Filter Costume Dust Needle Soot

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
  {I : Type} {U : UFrame I} {T : Theme I}
  {x : Yearly E T} {v : ∀ i, (x i).View}
  {A : T.Patch} {m n : T.Records} {d D : Deck U}
variable {ar : Arity} {old : Bands} {L : Ribbon K} {R : Roll x n}
  {z : ℕ} {r : I → RateCard}

open Emission Kiln Lander

private lemma repairable {K N : Ac.{0}} [Tensor K] [Tensor N]
    {m : Mill K Badge} {G : TFun K N} (g : Dust.Chart m G) :
    Nonempty (Repair g) :=
  ⟨⟨⟨m.r⟩,⟨fun _ _ => aid _⟩,fun _ => Slice.full _⟩⟩

private theorem receipt [YearLaw] [GearUpKit] (b : Board d D A m n) (on : E.On)
    (tall : ∀ i, Tall (x i) (v i)) (l : Correct E L)
    (one : ∀ j, old j → ar j = 1) :
    ∃ R, Receipt d D A m n x v ar old L R := by
  have : ∀ i, Nonempty (Repair ((x i).chart (n i))) :=
    fun _ => repairable _
  suffices ∀ᶠ i in U.f, ∃ r : Repair ((x i).chart (n i)),
      Rewound ((x i).eye (v i)) E.rank (D.tray i).badges ar
        (vintage old (D.tray i).badges) L r by
    obtain ⟨R,k⟩ := U.eventually_exists.mp this
    exact ⟨R,b,on,GearUpKit.equipped on (fun i => (tall i).toReady) v U,tall,l,k⟩
  filter_upwards [b.records] with i h
  obtain ⟨_,e,_,s,_⟩ := h
  rw [← e]
  have g := on.mill s.names
  exact YearLaw.rewind (tall i).shop on.rank (fun _ => ⟨_,on.rotor _⟩) l
    g.valid g.light g.heated ((tall i).valid _ s) ((tall i).sharp _ s) ((tall i).flat _ s)
    (fun _ hj => (vintage_iff.mp hj).1) (fun _ hj => one _ (vintage_iff.mp hj).2)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Script} {P : Plate l E s} {q : Fuel}
  {g h : Face}

private lemma fork {H : Tray} {δ : Dial} {u : Volume} {t : Tune}
    (o : Kitchen P q) (ready : ∀ i, (x i).Ready)
    (a : Aye P U H g x v n z r δ u) (good : Good δ t) (robust : Robust δ t)
    (k : ∀ᶠ i in U.f, Clean E.rank (counter x v i) H.badges ar (R i)) :
    Oracle U (H.shelf g) t r (counter x v) (pages x n) u ∧
      Yield U (H.shelf g) t r (counter x v) R.pages ar u := by
  obtain ⟨_,c,b,s⟩ := a.cooked
  have : ∀ᶠ i in U.f, Respected (c.stove i) E.rank :=
    .of_forall fun i => ⟨(ready i).rank, fun j X =>
      ((o.general.ready (c.width ⟨i,j⟩)).rank _).trans (o.ready.rank X)⟩
  exact ⟨good b,robust b s this ar R k⟩

private lemma rows (w : Receipt d D A m n x v ar old L R) :
    ∀ᶠ i in U.f, ∀ᶠ j in (D.epoch.inn i).f,
      Clean E.rank (counter x v j) (D.tray i).badges ar (R j) := by
  filter_upwards [D.epoch.eventually_iff.mp w.year,w.valid.sync] with i h s
  filter_upwards [h,s] with j yr t
  rw [t.badges, counter, counter_socket]
  exact yr.clean

-- From ../Lander/Kettle
private lemma total_continuous (V : Album) : Continuous (V.total g) := by
  refine continuous_finsetProd _ fun j _ => (V.continuous j).comp
    (continuous_const.prodMk (continuous_pi fun c => ?_))
  change Continuous (fun a : Col → ℝ => if c.1 = j then a c else 0)
  split_ifs <;> fun_prop

variable [SprintKit] [ShopFloorKit] [Flue] [SootKit]

private lemma weather {r : I → Schedule S.clock}
    (o : Kitchen P q) (w : Receipt d D A m n x v ar old L R) (un : D.Under h)
    (fuel : A.Fueled U q r) (refuels : Refuels P q x v D n h r) :
    Weather d D A m n x v ar old L R q.d (fares q r D.tray) := by
  have rd := fun i => (w.tall i).toReady
  have bill : tariffs x v = counter x v := funext (fun i => cost_actor _ _)
  have big : Board D D A n n :=
    ⟨w.valid,w.valid,Finset.Subset.refl _,w.big,w.big,(Theme.agree_equivalence _).refl n⟩
  refine ⟨w,w.mark fuel,big.mark fuel,?_,?_⟩
  · rw [bill]
    exact fun i => (ShopFloorKit.floor o.costumer (rd i) (v i)).workshop
  intro g cov
  obtain ⟨V,θ,δ,_,pos,lim,aye⟩ := o.forecast rd un w.big refuels cov
  obtain ⟨t,good,robust⟩ := SootKit.robust δ
  refine ⟨_,total_continuous V,fun hw => Finset.prod_pos (pos _ _ hw),
    ⟨V,θ,t,fun _ _ _ => rfl,lim,?_⟩,?_,aye.mono (fun _ => Aye.prices)⟩
  · rw [bill]
    filter_upwards [aye,rows w] with _ a k using fork o rd a good robust k
  · rw [bill]
    exact aye.mono (fun _ => Aye.ashes)

theorem Kitchen.festival [GearUpKit] [YearLaw] [Theme.GrowLaw] [CableKit]
    (o : Kitchen P q) (docks : P.Docks) : Festival P q := by
  constructor
  intro I J U V T x v A D b k r _ t e f h u tall un fuel can ent pass wide hf season brief rows
    d m L ar old ne sub ok corr one
  obtain ⟨n,bd⟩ := board un.valid sub ne can ok
  obtain ⟨R,w⟩ := receipt bd o.costumer tall corr one
  exact ⟨n,R,weather o w un fuel (Cruise.tour_refuels docks season wide
    (fun i => (tall i).toReady) hf un bd.big ent pass brief rows)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
