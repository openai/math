module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Pocket.PocketFlag
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Signal.GlitterPrice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Zoom

/-! Pocket plates for coins. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open scoped Ac
open Var Spindle
set_option autoImplicit false

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
variable [Measured N] [Measured C] [TensorMeasured C]
variable {S : Stage M N C}

open ED Torsion
open Code hiding Plane

variable [Phases] [Division] [TorsionData] [UnaryLaws]
variable [PhaseLaws] [TorsionLaws] [Random.API] [Degree.EnergyAPI.{0}]
variable [LengthComplete C] [Space C] [Space N] [SpaceTensor C] [Wired S]

open Signal


namespace Pocket

section
omit [Phases] [Division] [TorsionData] [UnaryLaws]
  [PhaseLaws] [TorsionLaws] [Random.API] [Degree.EnergyAPI.{0}]

def lin (j : Fin 3) : Axis2 →+ ℤ where
  toFun x := if j = 0 then x 0 else if j = 1 then x 1 else x 0 + x 1
  map_zero' := by simp
  map_add' _ _ := by split_ifs <;> simp;abel

def rate (j : Fin 3) (i : Fin 2) : Triple := Pi.single j (if i = 0 then -2 else 2)

lemma diag_eq (j x) :
    (fun i => diag (rate j i) (way x)) = steps (lin j x) := by
  funext i
  fin_cases j <;> simp [diag,form,rate,steps,lin,way] <;> split_ifs <;> ring

def z : Probe := (1,0)
def line (j : Fin 3) : Axis2 →+ Probe where
  toFun x := lin j x • z
  map_zero' := by simp
  map_add' _ _ := by simp [add_smul]

end

variable {X Y : N} {W : Bank N} (p : Pocket S) (g : Glitter X Y)

section
omit [Abel N] [Measured N]

omit [Phases] [Division] [TorsionData] [UnaryLaws]
  [PhaseLaws] [TorsionLaws] [Random.API] [Degree.EnergyAPI]
  [TensorMeasured C] [LengthComplete C] in
lemma linear : Linear p.load := (p.page 0).linear ()

@[instance_reducible] def mantle : Mantle Probe (p.page X) := ⟨p.valid X,fun _ => g.tile⟩


variable {g} (hg : W.backs g.pre)

@[instance_reducible] def plate (hg : W.backs g.pre) (j : Fin 3) : Plate W (p.page X) where
  a := (p.mantle g).pre (line j)
  n := 1
  ne := one_ne_zero
  iso _ _ := raw_q _
  backed _ := hg

lemma cash (j) :
    Rides (fun _ => p.plate hg j)
      (FlagChain.two (p.load.map g.post.enter).range) (rate j) 0 := by
  let m := p.mantle g
  refine Plate.rides _ (fun _ => le_rfl) (fun x => ?_)
  change Bill (m.room.par 1 (lin j x • z)) _ _ _ _
  rw [Mosaic.par,gain_one,inv_one,one_smul,diag_eq, ← g.enter p.load p.linear]
  refine (g.map _ p.linear).series (z:=z) rfl m.room z (fun _ _ => raw_q _) ?_ _
  intro d f hf
  have hf' : f ∈ (m.room.tile ()).roll z d 0 := hf
  have ht := Tape.incl_collect (D:=m.room.split) (T:=fun i => (m.room.tile i).roll z d 0) hf'
  change (fun s => (p.valid X).exit () (f s)) ∈ _ at ht
  rw [show (fun s => (p.valid X).exit () (f s)) = f from funext fun s =>
    (Mor.congr p.exit_eq _).trans (Mor.aid_apply _)] at ht
  exact ht

end


variable (h : S.Laws) (hx : 0 < len N X)
include h hx

lemma idle (r : Roll W (p.page X)) : (catalog S W).Coin r 0 := by
  refine ⟨_,_,fun _ => 0,p.one h hx,fun _ => Or.inl rfl,fun _ => le_rfl,
    fun x => ⟨_,_,tendsto_const_nhds,tendsto_const_nhds,fun k => ?_⟩⟩
  refine ⟨fun _ => len C (p.load X),fun _ => 0,fun _ => 0,?_,by simp,by simp,?_⟩
  · simp
  · intro i; fin_cases i
    change Sway ((r k).par x) ⊥ ⊤ (diag 0 (way x)) _ 0 0
    rw [show diag 0 (way x) = 0 by simp [diag,form]]
    exact Mosaic.Isotope.sway (a:=(r k).a.room) (r k).iso _ _

variable {g}

lemma pay (hg : W.backs g.pre) (j) :
    ∃ r : Roll W (p.page X),
      (catalog S W).Coin r 0 ∧ (catalog S W).Coin r (Pi.single j 1) := by
  obtain ⟨r,hr⟩ := Roll.scale (fun _ => p.plate hg j) (show (0:ℝ) ≤ 2⁻¹ by norm_num)
  have hd := hr (p.cash hg j)
  rw [smul_zero] at hd
  refine ⟨r,p.idle h hx _,_,_,_,p.two h hx _,fun i => ?_,hd⟩
  fin_cases i
  · right; funext k; simp [rate, Pi.single_apply];split <;> simp
  · left; funext k; simp [rate, Pi.single_apply]

end Pocket

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
