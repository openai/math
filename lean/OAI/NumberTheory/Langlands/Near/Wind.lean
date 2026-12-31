module

public import OAI.NumberTheory.Langlands.Near.SlopeAction
public import OAI.NumberTheory.Langlands.Near.Landing

/-!
# Producing gusts from Galois coefficients
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands.FF NearDisc
open scoped Analysis.Langlands.MNA

variable {p n : ℕ} [Fact p.Prime] [Theory] {I : Region} [I.IsBounded]
  {H : Type} [Group H] [TopologicalSpace H]
  {G : Subgroup (Gp p)}

structure Voice (t : Glass p I) (g : Gp p) extends Face p I I where
  χ : Glass p I
  tint (x) : map (ice I x) = ice I (veil g x)
  period : map t = χ*t

namespace Twist
variable (W : Twist G p n H) (g : G) {t : Glass p I}

/-- The central cocycle matrix, embedded as a constant FF column. -/
def brow (I : Region) [I.IsBounded] : Panel p n I H :=
  pour _ (W.c g 0).val

def bar (I : Region) [I.IsBounded] : Panel p n I H :=
  pour _ ((W.c g 0)⁻¹).val

lemma brow_bar : W.brow g I * W.bar g I = 1 := by
  rw [brow,bar,← map_mul,Units.mul_inv,map_one]

lemma sees (s) :
    see s (W.brow g I) = pour (Glass p I) (W.c g 0).val ∧
    see s (W.bar g I) = pour (Glass p I) ((W.c g 0)⁻¹).val := ⟨rfl,rfl⟩

omit [Theory] in
lemma c_origin_inv : W.c g⁻¹ 0 = (W.c g 0)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa using (W.cocycle g⁻¹ g 0).symm

lemma bar_brow : W.bar g I * W.brow g I = 1 := by
  rw [bar,brow,← map_mul,Units.inv_mul,map_one]

variable [IsTopologicalGroup H] [CompactSpace H]

lemma bar_pin (u k) :
    W.trail.pin I u (W.rudder g⁻¹ k) * W.bar g I = W.bar g I * W.trail.pin I u k := by
  cases u
  · rw [Trail.pin_false,Trail.pin_false,one_mul,mul_one]
  · have v : W.rho (W.rudder g⁻¹ k) * (W.c g 0)⁻¹ = (W.c g 0)⁻¹ * W.rho k := by
      rw [rudder_eq,c_origin_inv,inv_inv,mul_assoc _ (W.c g 0), mul_inv_cancel,mul_one]
    rw [Trail.pin_true,Trail.pin_true,bar,← map_mul,← map_mul]
    exact congrArg (pour _) (congrArg Units.val v)

lemma pin_brow (u k) :
    W.trail.pin I u k * W.brow g I = W.brow g I * W.trail.pin I u (W.rudder g⁻¹ k) := by
  rw [← one_mul (W.trail.pin I u k), ← brow_bar W g,
    mul_assoc _ (W.bar g I),← bar_pin,mul_assoc,mul_assoc,bar_brow,mul_one]

variable (v : Voice t g)

/-- Flow by semilinear conjugation and journey. -/
def wind : Panel p n I H →+ Panel p n I H where
  toFun X := W.brow g I * v.send (W.passage g⁻¹ 1) X * W.bar g I
  map_zero' := by rw [map_zero,mul_zero,zero_mul]
  map_add' _ _ := by rw [map_add,mul_add,add_mul]

omit [IsTopologicalGroup H] [CompactSpace H] in
lemma wind_eq (X) :
    W.wind g v X = W.brow g I * v.send (W.passage g⁻¹ 1) X * W.bar g I := rfl

lemma wind_band {u w} {X} (h : W.trail.Band u w X) :
    W.trail.Band u w (W.wind g v X) := by
  rw [wind_eq]
  have c : v.Clean (W.passage g⁻¹ 1) W.trail.S :=
    W.clean g⁻¹ (fun x => by rw [v.tint,InvMemClass.coe_inv,inv_inv])
      (map_one (melt 0))
  constructor
  · rw [brow,bar, ← pour_pour (Glass p I), ← pour_pour (Glass p I) ((W.c g 0)⁻¹).val]
    exact mul_mem (mul_mem (W.trail.pool_pour _) (c.pool h.pool)) (W.trail.pool_pour _)
  intro k
  rw [map_mul,map_mul,v.drift_send _ k _ (W.steer g⁻¹ 1 k),
    show drift k (W.brow g I) = W.brow g I from rfl,
    show drift k (W.bar g I) = W.bar g I from rfl]
  have e := congrArg (v.send (W.passage g⁻¹ 1)) (h.cov (W.rudder g⁻¹ k))
  rw [map_mul,map_mul,v.send_pin, v.send_pin] at e
  rw [← mul_assoc,← mul_assoc,pin_brow,mul_assoc _ _ (v.send _ _), e]
  simp only [mul_assoc,bar_pin]

def windRoot (a : Mat n (Glass p I)) :=
  pour _ (W.c g 0).val * v.map.mapMatrix a * pour (Glass p I) ((W.c g 0)⁻¹).val

omit [IsTopologicalGroup H] [CompactSpace H] in
lemma see_wind (s) (X) :
    see s (W.wind g v X) = W.windRoot g v (see (W.passage g⁻¹ 1 s) X) := by
  rw [wind_eq,map_mul,map_mul,Face.see_send, (sees ..).1, (sees ..).2,windRoot]

omit [IsTopologicalGroup H] [CompactSpace H] in
lemma wind_bend (z) (hz : Looping z) (X) :
    spin z (W.wind g v X) = W.wind g v (spin (veil g.val⁻¹ z) X) := by
  refine see_ext fun s => ?_
  rw [see_spin,see_wind,see_wind,see_spin]
  simp only [passage,one_mul,map_mul,hz.soil,InvMemClass.coe_inv,veil_mul]

omit [IsTopologicalGroup H] [CompactSpace H] in
lemma wind_smul (a : Glass p I) (X) :
    W.wind g v (a • X) = v.map a • W.wind g v X := by
  rw [wind_eq,wind_eq,Face.send_smul,mul_smul_comm,smul_mul_assoc]

def gust : W.trail.Gust t where
  χ := v.χ
  flow := W.wind g v
  root := W.windRoot g v
  band := W.wind_band g v
  root_flow X := by
    have e : W.passage g⁻¹ 1 (0,1) = (0,1) := by simp [passage,veil_zero]
    rw [eye,see_wind,e]
  root_center d := by
    rw [windRoot,map_smulAlg,map_pow,v.period,mul_pow,map_one,mul_smul_comm,
      smul_mul_assoc,mul_one, ← map_mul,Units.mul_inv,map_one,mul_smul]
  grow X := by rw [wind_smul,v.period]
  tall m X := by
    have e (s : Snow p × H) : v.map (ice I (W.passage g⁻¹ 1 s).1) = ice I s.1 ^ 1 := by
      rw [v.tint,pow_one]
      have h := veil_inv (g.val⁻¹) s.1
      rw [inv_inv] at h
      simp [passage,h]
    rw [wind_eq,wind_eq,v.send_climb _ _ e,one_mul,mul_climb,climb_mul]
  bend := ⟨_,(zest_loop p).veil _,W.wind_bend g v _ (zest_loop p)⟩

lemma gust_growth {f} {R} (h : Growth R f) :
    Growth R (fun i => (W.gust g v).flow (f i)) := by
  refine h.image (mul_nonneg (norm_nonneg (W.bar g I)) (norm_nonneg (W.brow g I))) (fun i => ?_)
  rw [mul_assoc,mul_comm ‖W.bar g I‖]
  exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left (Face.send_le ..) (norm_nonneg _))) (norm_nonneg _))

lemma carried {X} (h : W.trail.Band false true X) (x : Snow p)
    (e : g • soil 0 x = soil 0 x) :
    see (x,1) ((W.gust g v).flow X) * pour _ (W.c g 0).val =
      pour _ (W.c g (soil 0 x)).val * v.map.mapMatrix (see (veil g.val⁻¹ x,1) X) := by
  let y := veil g.val⁻¹ x
  let s := soil 0 x
  let k := W.ride g⁻¹ s 1
  have ks : W.c g s * W.rho k = W.c g 0 := by
    unfold k
    have iv : W.c g⁻¹ s = (W.c g s)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      simpa [s,e] using (W.cocycle g⁻¹ g s).symm
    rw [ride_eq,iv,map_one,mul_one,c_origin_inv,inv_inv,← mul_assoc,mul_inv_cancel,one_mul]
  have d : pour _ (W.rho k).val * see (y,k) X = see (y,1) X := by
    have b := congrArg (see (y,1)) (h.cov k)
    rw [map_mul,Trail.pin_false,mul_one,Trail.pin_true] at b
    have p : see (y,1) (drift k X) = see (y,k) X := by
      change see (y,1*k) X = _
      rw [one_mul]
    rw [p] at b
    exact b
  change see (x,1) (W.wind g v X) * _ = _ * v.map.mapMatrix (see (y,1) X)
  have pq : W.passage g⁻¹ 1 (x,1) = (y,k) := by simp [passage,y,k,s]
  rw [see_wind,pq,windRoot,mul_assoc (_ * _),← map_mul,Units.inv_mul,map_one,mul_one]
  rw [← d,map_mul,pour_map, ← mul_assoc, ← map_mul, ← Units.val_mul,ks]

open Filter Topology

lemma rel {K R} {d : ℕ} (r : W.trail.Rail I K) {f}
    (h : W.trail.Stack (I:=I) R false true (t^d • 1) f)
    (rp : 0 ≤ R) {x : Snow p} (small : ‖ice I x‖*R < 1)
    (e : g • soil 0 x = soil 0 x)
    {y} (ty : Tendsto (fun i => see (x,1) (f i)) atTop (𝓝 y)) :
    pour _ (W.c g (soil 0 x)).val * v.map.mapMatrix y =
      v.χ^d • y * pour _ (W.c g 0).val := by
  obtain ⟨z,hz,yx⟩ := orbit (x:=x) (y:=veil g.val⁻¹ x)
    (by rw [soil_veil]; exact (inv_smul_eq_iff.mpr e.symm).symm)
  have ty' : Tendsto (fun i => see (veil g.val⁻¹ x,1) (f i)) atTop (𝓝 y) := by
    rw [← yx]
    exact r.pivot h rp small ty hz
  have tg : Tendsto (fun i => see (x,1) ((W.gust g v).flow (f i))) atTop
      (𝓝 (pour _ (W.c g (soil 0 x)).val * v.map.mapMatrix y * pour _ ((W.c g 0)⁻¹).val)) := by
    refine ((((v.continuous_matrix.tendsto _).comp ty').const_mul _).mul_const _).congr fun i => ?_
    rw [Function.comp_apply]
    rw [← W.carried g v (h.jet i).band _ e,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]
  change _ = (W.gust g v).χ^d • y * _
  rw [← r.windy_limit h _ rp small (W.gust_growth _ _ h.growth) ty tg,
    mul_assoc (_ * _),← map_mul,Units.inv_mul,map_one,mul_one]

end Twist
end OAI.NumberTheory.Langlands.Near
