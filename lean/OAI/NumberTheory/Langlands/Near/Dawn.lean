module

public import OAI.NumberTheory.Langlands.Near.Wind
public import OAI.NumberTheory.Langlands.Near.Face.Bridge
public import OAI.NumberTheory.Langlands.Near.Vault
public import OAI.NumberTheory.Langlands.Near.Trail.Anchor
import OAI.NumberTheory.Langlands.Near.Shrink

/-!
# Annular transport
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands.FF NearDisc
open scoped Analysis.Langlands.MNA

variable {p n : ℕ} [Fact p.Prime] [Theory] {I : Region} [I.IsBounded]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {G : Subgroup (Gp p)}
  {J : Region} [J.IsBounded]

open Filter Topology

/-- The two transition maps agree up to the indicated weight. -/
def Chromatic (res phi : Face p I J) (d : ℕ) (X : Mat n (Glass p I)) : Prop :=
  phi.map.mapMatrix X = (p : Glass p J)^d • res.map.mapMatrix X

def Arrived (t : Glass p I) (res phi : Face p I J) (vg : (g : Gp p) → Voice t g)
    (W : Twist G p n H) (s : D p) : Prop :=
  ∃ d : ℕ, ∃ X Y : Mat n (Glass p I),
    Chromatic res phi d X ∧ Chromatic res phi d Y ∧ Y*X = (t^d*t^d) • 1 ∧
    ∀ g : G, g • s = s →
      pour _ (W.c g s).val * (vg g).map.mapMatrix X =
        (vg g).χ^d • X * pour _ (W.c g 0).val

omit [IsTopologicalGroup H] [CompactSpace H] in section
variable (p I)

private lemma light (R : ℝ) :
    ∀ᶠ s in 𝓝 (0 : D p), ∀ x : Snow p, soil 0 x = s → ‖ice I x‖*R < 1 := by
  obtain ⟨a,ap,b⟩ := ice_decay p I
  let f (s : D p) := ‖s.val‖ ^ a * max R 0
  have f0 : f 0 = 0 := by simp [f, Real.zero_rpow ap.ne']
  have c : Continuous f :=
    (continuous_subtype_val.norm.rpow_const (fun _ => .inr ap.le)).mul continuous_const
  filter_upwards [(c.tendsto 0).eventually (gt_mem_nhds (f0.trans_lt zero_lt_one))]
    with s hs x hx
  apply lt_of_le_of_lt _ hs
  rw [← hx]
  change ‖ice I x‖*R ≤ ‖melt 0 x‖ ^ a * max R 0
  rw [norm_melt]
  exact (mul_le_mul_of_nonneg_left (le_max_left ..) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (b _) (le_max_right ..))

end

variable {t : Glass p I} {res phi : Face p I J} {K L M : ℝ}

lemma dawn (hr : res.Rays) (hp : phi.Rays)
    (move : phi.map t = (p:Glass p J) * res.map t)
    (vg : (g : Gp p) → Voice t g) (W : Twist G p n H)
    (c : Costs t L)
    (r : W.trail.Rail I K) (s : W.trail.Rail J M) {d : ℕ}
    (q : W.trail.Quiet t d) :
    ∀ᶠ a in 𝓝 0, Arrived t res phi vg W a := by
  obtain ⟨R,rp,f⟩ := r.soar c q
  obtain ⟨x,bx⟩ := f false true
  obtain ⟨y,by'⟩ := f true false
  filter_upwards [light p I R,light p I (R^2),light p J R] with a i b j
  obtain ⟨z,rfl⟩ := soil_surj 0 a
  have rn := zero_le_one.trans rp
  obtain ⟨X,tx⟩ := r.converges (s:=(z,1)) bx rn (i z rfl)
  obtain ⟨Y,ty⟩ := r.converges (s:=(z,1)) by' rn (i z rfl)
  have e : phi.map (t^d) = (p:Glass p J)^d * res.map (t^d) := by
    rw [map_pow,map_pow,move,mul_pow]
  exact ⟨d,X,Y,Face.bridge s hp hr e rn bx (j z rfl) tx,
    Face.bridge s hp hr e rn by' (j z rfl) ty,
    r.inverse by' bx rp (b z rfl) ty tx,
    fun g h => W.rel g (vg g) r bx rn (i z rfl) h tx⟩

variable [DiskLaw] [PulseLaw] [Estimates] [WittData]

variable (n G) in
lemma trail_provider (hi : ¬ I.plus) (gap : Gaps p I K) :
    ∃ V ∈ 𝓝 (1 : Mat n ℚ_[p]), ∀ (H : Type) [Group H] [TopologicalSpace H]
      [IsTopologicalGroup H] [CompactSpace H] (W : Twist G p n H),
      (∀ k, (W.rho k).val ∈ V) → W.trail.Rail I K := by
  have near : ∀ᶠ a : Mat n ℚ_[p] in 𝓝 1, ‖a-1‖ ≤ (1/2/K)/2 := by
    have kp := zero_lt_one.trans_le gap.large
    filter_upwards [Metric.ball_mem_nhds (1 : Mat n ℚ_[p])
      (by positivity : 0 < (1/2/K)/2)] with a h
    rw [←dist_eq_norm]; exact le_of_lt h
  refine ⟨_, near.and (PulseLaw.converges p n), ?_⟩
  intro H _ _ _ _ W h
  have b := beats W (fun k => (h k).2)
  have pu : Purity W.trail.S := (summit p).purity W.S b
  exact Trail.rail (pu.safe _ hi) W.spins gap (fun k => (h k).1)

variable (vg : (g : Gp p) → Voice t g)

omit [IsTopologicalGroup H] [CompactSpace H] [DiskLaw] [PulseLaw] [Estimates] [WittData] in
lemma transfer {S : Type} [Group S] [TopologicalSpace S]
    {x y : D p} (W : Twist G p n H) {W' : Twist G p n S}
    (zero : ∀ g, W'.c g 0 = W.c g 0)
    (a : Arrived t res phi vg W' y)
    (P : (Mat n ℚ_[p])ˣ)
    (e : ∀ g : G, g • x = x → g • y = y ∧ W.c g x * P = P * W'.c g y) :
    Arrived t res phi vg W x := by
  obtain ⟨d,X,Y,hX,hY,inv,h⟩ := a
  refine ⟨d,pour _ P.val * X,Y * pour _ (P⁻¹).val,?_,?_,?_,fun g hx => ?_⟩
  · unfold Chromatic
    rw [map_mul,map_mul,pour_map,pour_map,hX,mul_smul_comm]
  · unfold Chromatic
    rw [map_mul,map_mul,pour_map,pour_map,hY,smul_mul_assoc]
  · rw [mul_assoc, ← mul_assoc (pour _ _), ← map_mul, Units.inv_mul,map_one,one_mul, inv]
  · rw [map_mul,pour_map, ← mul_assoc, ← map_mul, ← Units.val_mul, (e g hx).2,
      Units.val_mul, map_mul,mul_assoc,h g (e g hx).1,zero,
      ← mul_assoc, mul_smul_comm]

lemma daybreak (hi : ¬ I.plus) (hj : ¬ J.plus)
    (hr : res.Rays) (hp : phi.Rays)
    (move : phi.map t = (p:Glass p J) * res.map t)
    (bi : Gaps p I K) (bj : Gaps p J M) (c : Costs t L)
    (quiet : ∀ (S : Type) [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [CompactSpace S]
      (U : Twist G p n S), ∃ d, U.trail.Quiet t d)
    (W : Twist G p n H) :
    ∀ᶠ a in 𝓝 0, Arrived t res phi vg W a := by
  obtain ⟨_,ni,i⟩ := trail_provider n G hi bi
  obtain ⟨_,nj,j⟩ := trail_provider n G hj bj
  refine W.shrink (inter_mem ni nj) ?_
  intro S _ _ _ _ U b _ zero
  obtain ⟨d,q⟩ := quiet S U
  exact (dawn hr hp move vg U c (i S U (fun k => (b k).1))
    (j S U (fun k => (b k).2)) q).mono fun y a x => transfer vg W zero a

end OAI.NumberTheory.Langlands.Near
