module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Escape

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}
local notation "G" => GL2 (Ade K)

open scoped Pointwise

variable {R : Type} [CommRing R]

private def weight (x : GL2 R) : R := x.c * x⁻¹.c

private theorem weight_scalar (z : Rˣ) (x : GL2 R) :
    weight (scalar z * x) = weight x := by
  simp [weight, ← map_inv]
  rw [mul_comm _ (↑(z⁻¹) : R), mul_mul_mul_comm, Units.mul_inv, one_mul]

private theorem weight_diag (z : Rˣ) (x : GL2 R) :
    weight ((diagA z)⁻¹ * x * diagA z) = (z : R)^2 * weight x := by
  simp [weight, ← map_inv]
  ring

private theorem weight_wall (a) (r : Latch K) :
    weight (wall K a r) = Ade.diag (weight r.1) := by
  rw [wall_apply,weight_scalar,weight,← map_inv,map_c,map_c,← map_mul,weight]

namespace Side

variable (s : Side t K) {a : ℝ} (ground : FloorAt K a)

private theorem weight_ne {q δ} (h : s.Tagged q δ) : weight δ ≠ 0 := by
  rw [weight,inv_c]
  exact mul_ne_zero (s.lower h) (mul_ne_zero (Units.ne_zero _) (neg_ne_zero.mpr (s.lower h)))

private theorem undo {C D : Set G} (hc : IsCompact C) (hd : IsCompact D) :
    ∃ B : Set G, IsCompact B ∧ ∀ y ∈ D, ∀ z, whirl (Ade.map s.σ) z y ∈ C → z ∈ B := by
  let f (p : G × G) := p.1 * p.2 * (Ade.mapG s.σ p.1)⁻¹
  refine ⟨_,(hd.prod hc).image (f := f) (by unfold f; fun_prop),?_⟩
  intro y hy z hz
  exact ⟨(y,_),⟨hy,hz⟩,by simp [f,mul_assoc,Ade.mapG]⟩

include ground

private theorem bounded {B : Set G} (hb : IsCompact B) :
    ∃ N : ℕ, ∀ l r, s.Flag l r → ∀ n : ℕ,
      s.sight a r (diagA (Ade.dial K a ^ n)) ∈ B → n < N := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (ground.depart (hb.image (f := weight) (by unfold weight; fun_prop)))
  refine ⟨N,?_⟩
  intro l r h n hn
  by_contra! hi
  refine s.weight_ne h.1 (hN (n*2) (by omega) _ ⟨_,hn,?_⟩)
  have e : GL2.map (Ade.map s.σ) (diagA (Ade.dial K a ^ n)) =
      diagA (Ade.dial K a ^ n) := by
    rw [map_diagA]
    congr 1
    change Ade.mapU s.σ (Ade.dial K a ^ n) = _
    rw [map_pow,map_dial]
  rw [sight,whirl,e,weight_diag,weight_wall,
      Units.val_pow_eq_pow_val,pow_mul]

private theorem reduce {C : Set G} (hc : IsCompact C) :
    ∃ Y : Set G, IsCompact Y ∧ ∃ R : Set (Latch K), R.Finite ∧
      ∀ l r, s.Flag l r → ∀ x, s.sight a r x ∈ C →
        ∃ h, s.wind r h ∈ R ∧ ∃ y ∈ Y, x = wall K a h * y := by
  obtain ⟨D,hd,cover⟩ := ground.siegel
  obtain ⟨B,hb,mB⟩ := s.undo hc hd
  obtain ⟨N,short⟩ := s.bounded ground hb
  let f (n : ℕ) := diagA (Ade.dial K a ^ n)
  have hy := ((finite_Iio N).image f).isCompact.mul hd
  obtain ⟨A,ha,mA⟩ := s.undo hc hy
  refine ⟨_,hy,_,ground.discrete ha,?_⟩
  intro l r flag x hx
  obtain ⟨h,n,d,hd',rfl⟩ := cover x
  rw [mul_assoc,sight_wall] at hx
  have hn : n < N := short l _ ((s.flag_wind ..).mpr flag) n (mB d hd' _ (by
    rwa [sight,← whirl_mul]))
  have hym := Set.mul_mem_mul (mem_image_of_mem f (mem_Iio.mpr hn)) hd'
  exact ⟨h,mA _ hym _ hx,_,hym,mul_assoc ..⟩

theorem labels {C : Set G} (hc : IsCompact C) :
    {l | ∃ r, s.Flag l r ∧ ∃ x, s.sight a r x ∈ C}.Finite := by
  obtain ⟨_,_,R,hR,red⟩ := s.reduce ground hc
  have h (r) : {l | s.Flag l r}.Finite :=
    Set.Subsingleton.finite fun _ h _ h' => s.flag_unique h h'
  refine (hR.biUnion (fun r _ => h r)).subset ?_
  rintro l ⟨r,flag,x,hx⟩
  obtain ⟨z,hz,-⟩ := red l r flag x hx
  exact mem_biUnion hz ((s.flag_wind l r z).mpr flag)

theorem capture {q δ} (sol : s.Solves q δ) {C : Set G} (hc : IsCompact C) :
    ∃ D : Set G, IsCompact D ∧ ∀ x, s.orbit δ x ∈ C → ∃ z, s.line a q z * x ∈ D := by
  classical
  obtain ⟨Y,hY,R,hR,red⟩ := s.reduce ground hc
  let f (r) := Classical.epsilon (fun h => s.wind (δ,1) h = r)
  refine ⟨_,(hR.image (wall K a ∘ f)).isCompact.mul hY,?_⟩
  intro x hx
  obtain ⟨h,hr,y,hy,rfl⟩ := red (q,1) (δ,1) ⟨congrArg traceDet sol,rfl⟩ x (by rwa [sight_one])
  let r := s.wind (δ,1) h
  have he : s.wind (δ,1) (f r) = r :=
    Classical.epsilon_spec (show ∃ h', s.wind (δ,1) h' = r from ⟨h,rfl⟩)
  obtain ⟨z,e⟩ := (s.line_fiber sol 1 h (f r)).mp he.symm
  refine ⟨z,?_⟩
  rw [line,MonoidHom.comp_apply,← mul_assoc,← map_mul,e]
  exact Set.mul_mem_mul (mem_image_of_mem _ hr) hy

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
