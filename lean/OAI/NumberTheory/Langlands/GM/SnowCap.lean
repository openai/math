module

public import Mathlib.Analysis.Complex.Polynomial.Basic

public import OAI.NumberTheory.Langlands.GM.FlameSpan
public import OAI.NumberTheory.Langlands.GM.Patch
public import OAI.NumberTheory.Langlands.GM.RationalPoints

/-!
# A finite subgroup meeting components in crest over a number field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}


variable {D : Subfield ℂ}

lemma stable_crest (h : Stable D G) : Stable D (crest G) := by
  intro σ hσ x hx
  rw [crest_mem] at hx ⊢
  have hf : σ.mapMatrix (peak G) = peak G := by
    rw [peak, dHt_of]
    ext i j
    change σ ((diagonal (fun i => ((summit G).val i : ℂ))) i j) = _
    by_cases hi : i = j <;> simp [hi]
  exact ⟨h σ hσ x hx.1, hf ▸ hx.2.map σ.mapMatrix⟩

lemma over_tor (t : Tor G) : Over D (torPoint t) ↔ ∀ i, t (eps G i) ∈ D := by
  simp only [Over, val_torPoint]
  refine ⟨fun h i => by simpa using h i i, ?_⟩
  intro h i j
  by_cases hi : i = j <;> simp [hi, h]

lemma tor_root {n : ℕ} (hn : 0 < n) (t : Tor G) : ∃ u : Tor G, u^n = t := by
  obtain ⟨z,rfl⟩ := expTor_surjective t
  refine ⟨expTor ((n : ℂ)⁻¹ • z), ?_⟩
  ext w
  rw [AddChar.pow_apply, expTor_apply, expTor_apply, ← Complex.exp_nat_mul,
    AddMonoidHom.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (by exact_mod_cast hn.ne')]

lemma tor_tors {n : ℕ} (hn : 0 < n) : {t : Tor G | t^n = 1}.Finite := by
  apply Set.Finite.of_finite_image (f := fun (t : Tor G) i => t (eps G i)) _
    (fun _ _ _ _ h => tor_ext_eps (congrFun h))
  apply (Set.Finite.pi' (fun _ => (Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet)).subset
  rintro _ ⟨t,ht,rfl⟩ i
  change t^n = 1 at ht
  rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset hn, ← AddChar.pow_apply, ht]
  rfl

lemma meets_number (c : Crown G) (hd : NF D) (hg : Stable D G) :
    ∃ E, NF E ∧ D ≤ E ∧ ∃ B : Subgroup Aˣ, Meets G B ∧ Finite B ∧ ∀ x ∈ B, Over E x := by
  let K : Subgroup Aˣ := {
    carrier := {x | x ∈ crest G ∧ Over (alg ℂ) x}
    mul_mem' := fun hx hy => ⟨(crest G).mul_mem hx.1 hy.1, hx.2.mul hy.2⟩
    inv_mem' := fun hx => ⟨(crest G).inv_mem hx.1, hx.2.inv⟩
    one_mem' := ⟨(crest G).one_mem, Over.one⟩ }
  have hK : K ≤ crest G := fun _ hx => hx.1
  let T := (idComp ℂ (crest G)).subgroupOf K
  have hp : (idComp ℂ (crest G)).IsFiniteRelIndex K := Subgroup.isFiniteRelIndex_of_le_right _ hK
  have hn : T.Normal := idComp_normal.comap (Subgroup.inclusion hK)
  have get (x : K) (hx : x ∈ T) : ∃ t : Tor G, torPoint t = x.val := by
    change x.val ∈ (torPoint (G := G)).range
    rw [← c.crest_comp]
    exact hx
  have comm (x) (hx : x ∈ T) (y) (hy : y ∈ T) : x*y = y*x := by
    obtain ⟨t,et⟩ := get x hx
    obtain ⟨u,eu⟩ := get y hy
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← et, ← eu, ← map_mul, ← map_mul, mul_comm]
  have roots (n : ℕ) (pos : 0 < n) (x) (hx : x ∈ T) : ∃ y ∈ T, y ^ n = x := by
    obtain ⟨t,et⟩ := get x hx
    obtain ⟨u,rfl⟩ := tor_root pos t
    have hu : torPoint u ∈ idComp ℂ (crest G) := by rw [c.crest_comp]; exact ⟨_,rfl⟩
    have over : Over (alg ℂ) (torPoint u) := by
      rw [over_tor]
      have hf := x.property.2
      rw [← et, over_tor] at hf
      intro i
      have h := hf i
      rw [AddChar.pow_apply, mem_alg] at h
      exact mem_alg.mpr (IsAlgebraic.of_pow pos h)
    refine ⟨⟨_,idComp_le hu,over⟩, hu, Subtype.ext ?_⟩
    exact (map_pow _ _ _).symm.trans et
  have tors (n : ℕ) (pos : 0 < n) : {x | x ∈ T ∧ x ^ n = 1}.Finite := by
    apply ((tor_tors (G := G) pos).image torPoint |>.preimage Subtype.val_injective.injOn).subset
    rintro x ⟨hx,h1⟩
    obtain ⟨t,et⟩ := get x hx
    refine ⟨t, torPoint_injective ?_, et⟩
    rw [map_pow, map_one, et, ← Subgroup.coe_pow, h1, Subgroup.coe_one]
  obtain ⟨L,hfin,hrep⟩ := finite_patch T comm roots tors
  let B := L.map K.subtype
  have hBK : B ≤ K := by
    rintro _ ⟨x,_,rfl⟩; exact x.property
  have fin : (B : Set Aˣ).Finite := hfin.image K.subtype
  have : Finite B := fin.to_subtype
  obtain ⟨E,he,hde,hf⟩ := hd.exists_field (fun p : B × ι × ι => p.1.val.val p.2.1 p.2.2)
    (fun p => mem_alg.mp ((hBK p.1.property).2 _ _))
  refine ⟨E,he,hde,B,⟨hBK.trans hK, ?_⟩, this, fun x hx i j => hf (⟨x,hx⟩,i,j)⟩
  intro g hg'
  obtain ⟨a,ha,hga⟩ := c.crest_rep hg'
  have closed := c.crest_placed.closed
  have dense := ((stable_crest hg).mono hd.le_alg).invariant.dense closed
  obtain ⟨x,hx,hax⟩ := component_rep closed (fun _ h => h.1) dense ((crest G).inv_mem ha)
  rw [inv_inv] at hax
  obtain ⟨y,hy,hxy⟩ := hrep ⟨x⁻¹, K.inv_mem hx⟩
  refine ⟨y.val, ⟨_,hy,rfl⟩, ?_⟩
  have hxy' : x⁻¹ * y.val⁻¹ ∈ idComp ℂ (crest G) := hxy
  rw [show g * y.val⁻¹ = g * a⁻¹ * (a*x * (x⁻¹ * y.val⁻¹)) by group]
  exact (idComp ℂ G).mul_mem hga (idComp_mono crest_le ((idComp _ _).mul_mem hax hxy'))
