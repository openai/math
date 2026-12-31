module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Rig.Static
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rated
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sample
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Field panels from stages
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

open Thread Filter Topology EN

variable {p : ℕ} [Fact p.Prime] {J : Job}

/-- Aperture for the full chain job. -/
structure Cup (p : ℕ) [Fact p.Prime] (J : Job) where
  F : Sample p 0
  wide : J.width ≤ F.width

namespace Cup

variable (c : Cup p J)

abbrev q := Nat.card c.F
abbrev single := labOf c.F
abbrev two := c.single.lab.prod c.single.lab
abbrev three := c.two.prod c.single.lab

def v (x : c.F) : Cp p := c.F.lift x

def port (x : c.two) := (x.1 : c.F) * (x.2 : c.F)^J.m

def shear : c.three.Gate c.three := EN.shear c.single ⟨c.port,trivial⟩

def shift (x : Triple c.F) : c.F := x.2 + c.port x.1

lemma broad : 4*J.Q ≤ c.q * J.bottom := by
  have h := c.wide.trans c.F.width_le
  rw [Job.width,Job.base] at h
  rw [← Real.log_le_log_iff (by have := J.Qpos; positivity)
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) J.bottom_pos),
    Real.log_mul (by have := J.bottom_pos; exact_mod_cast Nat.card_pos.ne') J.bottom_pos.ne']
  linarith


lemma band {f} (h : Band J.bottom (4*J.Q) f) : Band J.bottom (c.q*J.bottom) f :=
  { h with mem := fun z hz => ⟨(h.mem z hz).1,(h.mem z hz).2.trans_le c.broad⟩ }

variable {T : Thermal (Cp p)}

lemma slot [FreshAPI] (r : T.Rated) :
    T.Slot c.q (fun _ => c.v) := by
  intro i w
  apply FreshAPI.residue (T.law i w) (T.side i w)
    (SubringClass.subtype (unitBall (Cp p))) (Ball.proj p 0) c.F.embed _ _
    ((Equiv.funUnique Unit c.F).symm.trans (Equiv.punitProd _).symm)
  · exact fun _ x => ⟨_,rfl,c.F.proj_lift x⟩
  · intro x; rw [r.abs]; exact x.property
  · intro x; rw [r.abs]; exact Ball.zero_iff_zero

open Triple Stencil

def error := Rig.discrepancy J c.v c.shift

lemma err (x) : ‖c.error x‖ < 1 := by
  let w : Whole p := c.F.lift x.2 +
    c.F.lift x.1.1*(c.F.lift x.1.2)^J.m - c.F.lift (c.shift x)
  have e : Ball.proj p 0 w = 0 := by
    simp only [w,map_add,map_mul,map_pow,map_sub,Sample.proj_lift,shift,port,sub_self]
  simpa [w,error,Rig.discrepancy,Rig.Z,Rig.Y,Rig.product,v,left,right,last,add_comm] using Ball.norm_lt e

variable (P : Stencil J)

def Small (a) := ∀ x, ‖c.error x‖ ≤ Real.exp (-(a*P.top))


lemma often_small : ∀ᶠ a in 𝓝 0, c.Small P a := by
  unfold Small
  rw [eventually_all]
  intro x
  exact (show Continuous (fun a => Real.exp (-(a*P.top))) by fun_prop).continuousAt.eventually
    (le_mem_nhds (by simpa using c.err x))

variable {P}

open Tensor

lemma accurate (r : T.Rated) (g : Rig P) (hs : c.Small P g.a) (i w) :
    g.Accurate c.v c.shift (T.τ i w) i.b where
  integral x := by
    rw [Tariff.charge_le_iff,r.abs,Tariff.size_zero]
    exact (c.F.lift x).property
  small x := by
    rw [Tariff.charge_le_iff,r.abs,Tariff.size,r.scale,mass,inv_inv,
      ← WithBot.coe_mul,mul_div_cancel₀ _ i.b_pos.ne']
    exact hs x
  sep := by
    rintro ⟨⟨l,r⟩,y⟩ ⟨⟨l',r'⟩,y'⟩
    simp only [left,right, shift]
    rintro rfl rfl e
    rw [add_right_cancel e]


variable (T)
variable (S : Stage P)

def desk (s : Spot) :=
  T.sensorOne c.single.lab (S.body s) (S.seaEx s 0) (fun _ => c.v)

def screen :=
  T.sensorOne c.single.lab S.base S.skyEx (fun _ => c.v)

def still : Panel T c.three :=
  ((c.desk T S J.left).prod (c.desk T S J.right)).prod (c.screen T S)

def moving : Panel T c.three := (c.still T S).gate c.shear.symm


private lemma sensor_pull {L : Type} (B : Body) (f : ℂ → ℝ)
    (b t d) (j : L → c.F) :
    (pull j ((T.sensorOne c.single.lab B f (fun _ => c.v)).draw b t)).place (pt d 0 + ·) =
    burst B (fun z => B z + f z) d b c.v j := by
  rw [Thermal.sensorOne_draw]
  have e := pull_burst (b := b) j B (fun z => B z + f z) d c.v id
  rw [pull, burst_eq, ← Sheet.place_map] at e
  exact e

def layer (g : Rig P) (b) (k : Triple c.F → c.F) (d) :=
  burst (g.body J.left) (g.sea J.left 0) d b c.v left *
    burst (g.body J.right) (g.sea J.right 0) d b c.v right *
      burst g.base g.sky d b c.v k

lemma still_draw (g : Rig P) (b t d) :
    ((c.still T g.toStage).draw b t).place (pt d 0 + ·) = c.layer g b last d := by
  change (pull Prod.fst
    (pull Prod.fst ((c.desk T g.toStage J.left).draw b t) *
      pull Prod.snd ((c.desk T g.toStage J.right).draw b t)) *
    pull Prod.snd ((c.screen T g.toStage).draw b t)).place _ = _
  rw [pull_mul, pull_pull, pull_pull, Sheet.place_mul, Sheet.place_mul,desk,desk,screen,
    c.sensor_pull,c.sensor_pull,c.sensor_pull]
  rfl

lemma moving_draw (g : Rig P) (b t d) :
    ((c.moving T g.toStage).draw b t).place (pt d 0 + ·) = c.layer g b c.shift d := by
  change (((c.still T g.toStage).draw b t).map (fun v => v ∘ c.shear)).place _ = _
  rw [Sheet.place_map,c.still_draw]
  let f : Triple c.F → Triple c.F := c.shear
  change pull f (c.layer g b last d) = _
  rw [layer,pull_mul,pull_mul]
  simp only [pull_burst]
  rfl

lemma bill_layer [Fintype c.F] (g : Rig P) (j) (i : Thread.Index) (w) (e : g.σ = i.s * j)
    {x y : Panel T c.three} {l r}
    (hx : ∀ d, (x.draw i.b (T.tag i w)).place (pt d 0 + ·) = c.layer g i.b l d)
    (hy : ∀ d, (y.draw i.b (T.tag i w)).place (pt d 0 + ·) = c.layer g i.b r d) :
    x.bill y j i w = g.charge i.b c.v (T.p i w) l r := by
  have t := hx 0
  rw [show (pt 0 0 + ·) = id from funext fun _ => zero_add _, Sheet.place_id] at t
  rw [Panel.bill, ← e,hy,t,Rig.charge,total_bill]
  rw [show (fun v : c.three → Cp p => ∑ᶠ a, v a) =
    (fun v : Triple c.F → Cp p => ∑ a, v a) from
      funext (fun v : Triple c.F → Cp p => finsum_eq_sum_of_fintype v)]
  simp only [layer,Rig.ports,Rig.stop,Rig.both,g.twin_burst]
  ac_rfl

end Cup
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
