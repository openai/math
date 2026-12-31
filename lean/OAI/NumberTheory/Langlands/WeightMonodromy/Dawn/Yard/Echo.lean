module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Fuel
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
import OAI.NumberTheory.Langlands.PNT.Over
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Yard.Slab
import OAI.NumberTheory.Langlands.SearchCross
import OAI.NumberTheory.Langlands.WeightMonodromy.Digits
import OAI.NumberTheory.Langlands.RampLevels

/-!
# Echoes

For two narrow slots related by a prime translation, use a
coincidence at greater width. Take width kX, log-accuracy X,
k the physical order. Projecting the wide mark of the old slot
does not lose generic rank. Losses from the projection are thus
controlled, in sum, by that mark's proxy cost, polynomial in X.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Yard
open Restr Restr.Packet Fold Search Beacon Real _root_.Filter Topology PNT

variable {K P : GField} {r : Request K P} (y : Yard r)
    {ℓ u : ℝ}

section

def station (r : Request K P) (j g : K.G) : Set (FinPlace P) :=
  {v | (FinPlace.ratEquiv.symm v.p).Unram K ∧ (r.basePlace v).arFrob ℚ = g * j⁻¹}

set_option backward.isDefEq.respectTransparency.types false in
lemma law_station [Chebotarev] (r : Request K P) (j g : K.G) :
    HasPrimeLaw .std (overPrimes P) ((station r j g).indicator (weights P)) (K.d : ℝ)⁻¹ := by
  have hl : OverLabels (GField.incl r.le) ∅
      {v | (FinPlace.ratEquiv.symm v.p).Unram K} (fun v => (r.basePlace v).arFrob ℚ) :=
    fun _ _ hu => ⟨hu,rfl⟩
  have h := Chebotarev.standard.over hl (g * j⁻¹)
  convert h using 1
  ext v
  simp [station,Set.indicator,pointWeight,Request.basePlace]

end

def proj (W : ℝ) : Mor (y.s.tile W) (y.s.tile y.W) :=
  y.s.desk.proj K r.anchor W y.W 0

variable [OrbitLaw]

lemma pass {W} (hw : y.W ≤ W) (hv : Valid ℓ u) (g z) :
    let x := y.cell g z (z+ℓ) u
    let m := y.s.ink.mark W x
    let f := y.s.ink.cue W x
    Crosses (y.proj W) f (y.b.sig g z ℓ u) ∧ f.gt 0 ≤ m ∧
      m ⊓ (y.s.R.gen.map (y.proj W)).ker = ⊥ := by
  intro x m f
  have cut : Desk.Cut W y.W 0 := ⟨y.pos.le,le_rfl,by simpa⟩
  have h := y.fits hv g z
  have h' : FitsPeak y.s W x := fun a => (h a).trans hw
  refine ⟨⟨Score.ramp_range _, Score.ramp_range _, fun t ht => ?_⟩,
    (h'.support y.law).le, ?_⟩
  · unfold f; dsimp only [b]
    rw [h'.ge y.law,h.ge y.law, ite_eq_right ht.not_ge, ite_eq_right ht.not_ge]
    exact y.law.paint.project cut _
  have he : rk ((y.s.R.gen.map (y.proj W)).push m) +
      rk (m ⊓ (y.s.R.gen.map (y.proj W)).ker) = rk m :=
    (len _).sb_push_add ..
  have eq : (y.s.R.gen.map (y.proj W)).push m = y.s.ink.mark y.W x :=
    y.law.paint.project cut _
  rw [eq,h.rk_mark y.law,h'.rk_mark y.law] at he
  exact (eq_of_le_of_rk_ge bot_le (by rw [rk_bot]; linarith)).symm

variable {c : ℝ}

def fare (K : GField) (c k z ℓ X : ℝ) :=
  (k*X*k*ℓ + c*K.d*k^2*(X + X^8)) * exp (z+ℓ)

def drift (k X : ℝ) :=
  (k*X + K.d * (k*X/y.phase.L)) * exp (-X)

omit [OrbitLaw] in
lemma drift_zero (k : ℝ) : Tendsto (y.drift k) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul
    (k + K.d * (k/y.phase.L))
  rw [mul_zero] at h
  exact h.congr fun x => by unfold drift; ring

omit [OrbitLaw] in
lemma fare_zero (K : GField) (c k z ℓ : ℝ) :
    Tendsto (fun X => fare K c k z ℓ X / exp X) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul
    ((k*k*ℓ+c*K.d*k^2)*exp (z+ℓ))).add
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).const_mul (c*K.d*k^2*exp (z+ℓ)))
  rw [mul_zero,mul_zero,add_zero] at h
  exact h.congr fun x => by unfold fare; rw [exp_neg]; ring

lemma wide_fee (hp : y.s.Price c) (hc : 1 ≤ c) (hv : Valid ℓ u)
    (g z X) (hx : y.phase.L ≤ X) (hf : Yard.floor r c ≤ X) :
    let k := u*y.V
    ∃ U, dist (y.s.ink.mark (k*X) (y.cell g z (z+ℓ) u)) U ≤ y.drift k X ∧
      -(↑(fare K c k z ℓ X) : EReal) ≤ y.s.R.d (y.s.tile (k*X)) U := by
  intro k
  have hk := mul_pos hv.u_pos y.vpos
  have hl := y.L_pos
  have hx' := hl.trans_le hx
  let Y : Yard r := { y with W := k*X, pos := mul_pos hk hx' }
  have e : y.phase.L / X * Y.V = k := by
    change y.phase.L / X * (k*X/y.phase.L) = k
    field_simp
  obtain ⟨U,hU,hd⟩ := Y.entry hp hc hf
    ⟨hv.pos,hv.short,div_pos hl hx', (div_le_one hx').mpr hx⟩ g z
  rw [cell,e] at hU
  rw [quote,quote0,e] at hd
  exact ⟨U,hU,EReal.neg_le.mpr hd⟩

variable [PitchAPI]

lemma highway (hp : y.s.Price c) (hc : 1 ≤ c) (hv : Valid ℓ u) (j g z) :
    Highway y.s.rooms (overPrimes P) (station r j g) (u*y.V) z (y.b.sig g z ℓ u)
      (fun v => y.b.sig j (z+(overPrimes P).L v) ℓ u) := by
  let k := u*y.V
  have hk := mul_pos hv.u_pos y.vpos
  intro ε he
  refine ⟨_, fare_zero K c k z ℓ, ?_⟩
  filter_upwards [(y.drift_zero k).eventually (ge_mem_nhds he),
    eventually_ge_atTop y.phase.L, eventually_ge_atTop (Yard.floor r c),
    eventually_ge_atTop (y.W / k)] with X he hx hf hw
  have hW : y.W ≤ k*X := (div_le_iff₀' hk).mp hw
  obtain ⟨U,hU,hd⟩ := y.wide_fee hp hc hv g z X hx hf
  obtain ⟨a,b,d⟩ := y.pass hW hv g z
  refine ⟨_,_,_,_,U,a,b,d,hU.trans he,hd,?_⟩
  rintro v ⟨⟨hu,hs⟩,hv'⟩
  refine ⟨_, (y.pass hW hv j _).1, ?_⟩
  have h := (PitchAPI.pitch y.law).wide v hu g z ℓ k ⟨hv.pos.le,hv.short⟩ hk
    (show k * logPrime v.p ≤ k*X from mul_le_mul_of_nonneg_left hv' hk.le)
  dsimp only at h
  rw [hs, mul_inv_rev, inv_inv, mul_assoc j,inv_mul_cancel,mul_one,
    mul_right_comm _ (logPrime v.p)] at h
  exact h

public lemma sound [Chebotarev] [HeatResults] : Sound := by
  intro K P r y c hp hc Ω l Λ D hd ℓ u hv j
  have hk := mul_pos hv.u_pos y.vpos
  have he : y.W*u / y.b.A = (u*y.V)*(K.d : ℝ)⁻¹ := by
    rw [y.A_eq,V]
    ring
  rw [he]
  refine Spark.broadcast_of_highway y.law.flat
    (mul_pos (sqrt_pos_of_pos y.den_pos) hd.basic.pos)
    (AR.spark _ hd.loc) ?_ (law_station r j) hk
    (y.highway hp hc hv j)
  exact fun _ _ _ h h' => mul_right_cancel (h.2.symm.trans h'.2)

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Yard
