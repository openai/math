module
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Basalt
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Royalty
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide.Splice
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Mount
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide.Glaze

/-! # Brass: splicing criterion -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

class ResinLaw : Prop where
  complete [Serre.Available.{0}] {I : Type} (U : UFrame I) [U.CI] (H : I → Heart) :
    LengthComplete (Heart.plan U H).cat

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
open PIT Supply Wall Emission Peak Cleaver _root_.CategoryTheory DG

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {R : Roster} {S : Wall.Shape R}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
  {b : x.Buttons} {j : ℕ → ℕ} {u : x.Daywheel b j m F}
  {H : F → ℚ}
open Cuisine Cuisine.Quest LongBridge
variable {c : Curtain D.office.lamp (x.lamp m)} (g : Quest.Glass U c)
variable (q : D.Quartz u)

open Cache
variable (i : ((x.stage U).bill F m).seeds.Obj)
    (a : Probe.Line ℚ (F.degrees j))
open Cache.Stand
variable {Z : Type} (Ω : Z)
variable (y : D.paidEye)
variable (r : Row Z (venue x U F m).C.Obj)
  (s : Row Z (D.paint.bill.test.Rep D.berth.mint.metal.C).Obj)
  (f : r.src ≅ (gen x U F m).obj i)
  (k : s.src ≅ D.berth.seed.obj (D.door.obj i))

variable {s}

variable (D) in
abbrev VaultRow
    (B : Batch (x.machine m).N) (v : Vault D.office.lamp)
    {Y : (till U D.office.lamp).C} (β : Z → Mor (v.cash U B) Y) :
    Row Z D.berth.mint.metal.C.Obj :=
  (Row.mk _ _ β).map D.berth.mint.up

abbrev Quartz.trace :=
  Slide.trace (q.officePen.f.obj a) D.berth.mint
/-- Paid success at the peg through the vault. -/
def Brass
    (B : Batch (x.machine m).N) (e : Tape (x.machine m) (q.peg i a) B)
    (v : Vault D.office.lamp)
    {Y : (till U D.office.lamp).C} (β : Z → Mor (v.cash U B) Y) : Prop :=
  ∃ l, ∃ n : s.map (q.trace a) ≅ D.VaultRow B v β,
    n.hom.src =
      (q.trace a).map k.hom ≫
      (Slide.coin y (q.officePen.f.obj a) (D.door.obj i) l).hom ≫
      D.berth.mint.up.map ((q.tillVault i a).map v U e)

variable [GeneralizedBooleanAlgebra Z] (z : Recipe U (x.lamp m) Z) (ℓ : Qty)

variable [DepositLaw] (h : D.Fits b j)

abbrev basaltSee :=
  see x U F m (alloy (h.basalt g)) (q.wallPen.f.obj a)
variable {g q i a Ω y r f k z ℓ h}
variable {B : Batch (x.machine m).N} {e : Tape (x.machine m) (q.peg i a) B}
    {v : Vault D.office.lamp} {Y : (till U D.office.lamp).C} {β : Z → Mor (v.cash U B) Y}

section
variable [LengthComplete (coeff x U m).C] [LengthComplete (till U D.office.lamp).C]

open Slide

set_option backward.isDefEq.lazyProjDelta false
theorem brass_receipt [MintLaw]
    (t : sight (h.basalt g))
    (sale : Royalty g Ω B v (z.k ℓ B) β)
    (funds : ∃ μ, Assembly Ω (z.k ℓ B) μ (due x U m z Ω ℓ B).cash)
    (earned : Earns x U m F z Ω r i f.hom (q.wallPen.f.obj a) ℓ B e) :
    ∃ l : q.payable i a,
    ∃ n : r.map (basaltSee g q a h) ≅ D.VaultRow B v β,
      n.hom.src =
        (basaltSee g q a h).map f.hom ≫
        (t.iso i (q.wallPen.f.obj a) l).hom ≫
        (alloy (h.basalt g)).up.map (mealMap U _ e) ≫
        D.berth.mint.up.map sale.ray.iso.hom := by
  obtain ⟨l,earns⟩ := earned
  obtain ⟨n,hn⟩ := earns (alloy (h.basalt g)) (alloy_good _) t
  obtain ⟨j,hj⟩ := sale.agreement funds
  refine ⟨l,n ≪≫ Row.mapIso j D.berth.mint.up, ?_⟩
  change n.hom.src ≫ D.berth.mint.up.map j.hom.src = _
  erw [hn,hj,Category.assoc,Category.assoc]
  rfl
end

open Slide
variable [DayLaw] [CastLaw] [MintLaw] [BUP.Law]

set_option backward.isDefEq.lazyProjDelta false
theorem Brass.splice [ResinLaw] (charge : Brass q i a y k B e v β)
    (t : sight (h.basalt g))
    (sale : Royalty g Ω B v (z.k ℓ B) β)
    (funds : ∃ μ, Assembly Ω (z.k ℓ B) μ (due x U m z Ω ℓ B).cash)
    (earned : Earns x U m F z Ω r i f.hom (q.wallPen.f.obj a) ℓ B e) :
    Nonempty (Splice (q.glide (h.basalt g) h) t y (surge D.metal) Ω r s f k a) := by
  let := h.ci
  have : LengthComplete (coeff x U m).C :=
    ResinLaw.complete U (fun i => (x.lamp m i).H)
  have : LengthComplete (till U D.office.lamp).C :=
    ResinLaw.complete U (fun i => (D.office.lamp i).Short)
  obtain ⟨l,n,hn⟩ := brass_receipt t sale funds earned
  obtain ⟨_,j,hj⟩ := charge
  exact ⟨⟨l, D.VaultRow B v β, gilt D.metal_good sale.assembled, _, _,
    basalt_transfers g q i a h l sale.ray e, n,j, hn,hj⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
