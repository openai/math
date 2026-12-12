module
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.DatumTransitive
import OAI.NumberTheory.Transcendence.MixedTate.Jets.JointBlocks
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Darboux
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Rational
import OAI.NumberTheory.Transcendence.Exponential.CM.PosDef
import OAI.NumberTheory.Transcendence.Groups.Group.Descent

/-!
# Existence of a symplectic realization

A matching to a datum with an embedding in a product of Siegel data gives
a tuple of polarizable representations for a Hodge map at some base point.
To move to a prescribed point (possibly across components), we may need to
conjugate by a **complex** point with real adjoint image. The Hodge maps
remain real, but it is not clear a priori that in a given block we'd retain
a polarization, even up to sign.

We show that we can repolarize over ℚ: pull back as a sesquilinear form,
take real part, and take a rational approximation in a space of
semi-invariant forms. Then we use Darboux normalization. This allows us
to take the direct sum. We obtain a realization after passing to a suitable
subgroup making the similitudes compatible.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Groups Matrix Set
open Exponential.Siegel hiding DefinedOver
open scoped Matrix.Norms.Elementwise commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
  {K : Subgroup (GL l ℂ)} {x y : HMap n} {g : ℕ}


open scoped ComplexOrder

namespace Polarization

def forms (G : Subgroup (GL n ℂ)) (E : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {B | Bᵀ = -B ∧ ∀ a ∈ G, ∀ c, Sim E a c → Sim B a c}
  zero_mem' := by simp [Sim]
  add_mem' := by
    rintro _ _ ⟨h, h'⟩ ⟨k, k'⟩
    exact ⟨by rw [transpose_add, h, k, neg_add], fun a ha c hc => by
      rw [Sim, mul_add, add_mul, h' a ha c hc, k' a ha c hc, smul_add]⟩
  smul_mem' := by
    rintro z _ ⟨h, k⟩
    exact ⟨by rw [transpose_smul, h, smul_neg], fun a ha c hc => by
      rw [Sim, mul_smul_comm, smul_mul_assoc, k a ha c hc, smul_comm]⟩

variable {E : Matrix n n ℂ}

lemma semi_twist (hr : DefinedOver ℚ (G : Set (GL n ℂ))) (hE : IsRationalPoint ℚ E)
    {B} (h : ∀ a ∈ G, ∀ c, Sim E a c → Sim B a c)
    (σ : GalC) : ∀ a ∈ G, ∀ c, Sim E a c → Sim (twist σ B) a c := by
  intro a ha c hc
  have := hc.twist_map σ.symm
  rw [hE _ (.rat _)] at this
  simpa only [twist_twist_symm] using
    (h _ (hr _ (.rat _) ha) _ this).twist_map σ

lemma rational (hr : DefinedOver ℚ (G : Set (GL n ℂ))) (hE : IsRationalPoint ℚ E) :
    DefinedOver ℚ (forms G E : Set (Matrix n n ℂ)) := by
  rintro σ _ B ⟨h, k⟩
  exact ⟨by rw [← twist_matrix_transpose, h, twist_neg], semi_twist hr hE k σ⟩

lemma semi_transport {u : GL n ℂ} {c} (hu : Sim E u c)
    (hz : u⁻¹ * twist cc u ∈ subgroupCenter G) :
    ∀ a ∈ G, ∀ d, Sim E a d → Sim (u.valᴴ * E * u.val) a d := by
  intro a ha d hd
  let z := u⁻¹ * twist cc u
  have ez : twist cc u.val = u.val * z.val := congrArg Units.val
    (show twist cc u = u * z by simp [z])
  have ea : a.valᵀ * z.valᵀ = z.valᵀ * a.valᵀ := by
    simp only [← transpose_mul, ← Units.val_mul, z, (mem_subgroupCenter.mp hz).2 a ha]
  rw [conjTranspose_cc, ez, transpose_mul, mul_assoc _ _ E, mul_assoc, hu, mul_smul_comm, Sim,
    mul_smul_comm, smul_mul_assoc, ← mul_assoc, ea, mul_assoc _ _ E, mul_assoc, hd, mul_smul_comm, smul_comm]

omit [Fintype n] [DecidableEq n] in
lemma cc_pos {M : Matrix n n ℂ} (h : M.PosDef) : (twist cc M).PosDef := by
  rw [← transpose_transpose (twist cc M), ← conjTranspose_cc, h.isHermitian.eq]
  exact h.transpose

lemma transported (hr : DefinedOver ℚ (G : Set (GL n ℂ))) (hE : IsRationalPoint ℚ E)
    (hs : Eᵀ = -E) {T} (hp : (E * T).PosDef) {u : GL n ℂ} {c} (hu : Sim E u c)
    (hz : u⁻¹ * twist cc u ∈ subgroupCenter G)
    {S} (he : u.val * cx S = T * u.val) :
    ∃ B ∈ realSlice (forms G E), (B * S).PosDef := by
  let M := u.valᴴ * E * u.val
  have hM : Mᴴ = -M := by
    unfold M
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_cc E,
      hE _ (.rat _), hs, neg_mul, mul_neg, mul_assoc]
  have ht : Mᵀ = -twist cc M := by
    rw [conjTranspose_cc] at hM
    rw [← transpose_transpose (twist cc M), hM, transpose_neg, neg_neg]
  have hv := semi_transport hu hz
  have hw : (M * cx S).PosDef := by
    rw [show M = _ from rfl, mul_assoc, he, ← mul_assoc, mul_assoc _ E T]
    exact hp.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit u.isUnit)
  have hx : twist cc (M + twist cc M) = M + twist cc M := by rw [twist_add, cc_cc, add_comm]
  refine ⟨(M + twist cc M).map Complex.re, show cx _ ∈ forms G E from ?_,
    (Exponential.posDef_map_ofReal_iff _).mp (show (cx _).PosDef from ?_)⟩
  · rw [cx_re hx]
    refine ⟨by rw [transpose_add, ht, ← conjTranspose_cc, hM, add_comm, neg_add], ?_⟩
    intro a ha d hd
    rw [Sim, mul_add, add_mul, show Sim M a d from hv a ha d hd,
      semi_twist (B := M) hr hE hv cc a ha d hd, smul_add]
  · rw [cx_mul, cx_re hx, add_mul]
    exact hw.add (by simpa only [twist_mul, cc_cx] using cc_pos hw)

lemma approx (hr : DefinedOver ℚ (G : Set (GL n ℂ))) (hE : IsRationalPoint ℚ E)
    {S} (hS : S * S = -1) {a} (ha : a ∈ G) (hv : a.val = cx S) (hs : Sim E a 1)
    (h : ∃ B ∈ realSlice (forms G E), (B * S).PosDef) :
    ∃ F, cx (rx F) ∈ forms G E ∧ Fᵀ = -F ∧ (rx F * S).PosDef := by
  obtain ⟨B, hB, hp⟩ := h
  have hr' : Exponential.Siegel.DefinedOver ℚ (realSlice (forms G E)) :=
    realSlice_rat (rational hr hE)
  have hc : ContinuousAt (fun X => X * S) B := by fun_prop
  obtain ⟨-, hf, hF, F, rfl⟩ := mem_closure_iff_nhds.mp (hr'.closure_rat hB) _
    (hc.eventually (MatrixAnalytic.eventually_posDef hp))
  refine ⟨F, hF, rx_injective (cx_inj ?_), hf (cx_inj ?_)⟩
  · rw [rx_transpose, cx_transpose, rx_neg, cx_neg]
    exact hF.1
  · change cx (rx F) ∈ forms G E at hF
    have := hF.2 a ha 1 hs
    rw [Sim, hv, Units.val_one, one_smul] at this
    rw [cx_transpose, cx_mul, transpose_mul, hF.1, mul_neg]
    nth_rw 2 [← this]
    rw [mul_assoc _ (cx S), cx_sq hS, mul_neg_one]

lemma normalize {S : EndMat g} (hS : S * S = -1) {F} (hF : Fᵀ = -F) (hp : (rx F * S).PosDef) :
    ∃ (d : GL (Idx g) ℂ), IsRationalPoint ℚ d ∧
      d.valᵀ * cx (rx F) * d.val = J (Fin g) ℂ ∧
      ∃ τ : Mat g, IsSiegel τ ∧ (d⁻¹).val * cx S * d.val = cx (C τ) := by
  obtain ⟨k, P, Q, τ, h₁, h₂, he, hτ, hs⟩ := siegel_normalize S F hS hF hp
  have hk : g = k := by
    have := trace_mul_comm P Q
    rw [h₁, h₂, trace_one, trace_one, Nat.cast_inj] at this
    simp [Idx] at this
    omega
  subst k
  let d : GL (Idx g) ℂ := ⟨cx (rx P), cx (rx Q),
    by rw [← cx_mul, ← rx_mul, h₁, rx_one, cx_one],
    by rw [← cx_mul, ← rx_mul, h₂, rx_one, cx_one]⟩
  refine ⟨d, ?_, ?_, τ, hτ, ?_⟩
  · intro σ _
    ext i j
    change σ (Complex.ofReal (P i j)) = Complex.ofReal (P i j)
    simp
  · simpa only [Function.comp_apply, rx_mul, rx_transpose, rx_J, cx_J, cx_mul, cx_transpose]
      using congrArg (cx ∘ rx) he
  · rw [mul_assoc, show cx S * d.val = d.val * cx (C τ) from by
      simpa only [cx_mul] using congrArg cx hs.symm,
      ← mul_assoc, Units.inv_mul, one_mul]

lemma sign {T : EndMat g} (h : Valid T ∨ Valid (-T)) :
    cx T * cx T = -1 ∧
      ∃ E, IsRationalPoint ℚ E ∧ Eᵀ = -E ∧ (E * cx T).PosDef ∧
        ∀ a : GL (Idx g) ℂ, IsGSp a → ∃ c, Sim E a c := by
  have hr : IsRationalPoint ℚ (J (Fin g) ℂ) := fun σ _ => twist_J σ
  have hp (S : EndMat g) (h : Valid S) : (J (Fin g) ℂ * cx S).PosDef := by
    rw [← cx_J, ← cx_mul]
    exact (Exponential.posDef_map_ofReal_iff _).mpr h.2
  rcases h with h|h
  · exact ⟨cx_sq h.1, _, hr, J_transpose _ _, hp _ h, fun _ ha => ha⟩
  · refine ⟨by simpa only [cx_neg, neg_mul_neg] using cx_sq h.1, _, hr.neg,
      by rw [transpose_neg, J_transpose],
      by simpa only [cx_neg, mul_neg, neg_mul] using hp _ h, ?_⟩
    rintro a ⟨c, hc⟩
    exact ⟨c, by rw [Sim, mul_neg, neg_mul, hc, smul_neg]⟩

lemma sim_of_pos {T : Matrix n n ℂ} (hT : T * T = -1) (ht : twist cc T = T)
    (hE : twist cc E = E) (hs : Eᵀ = -E) (hp : (E * T).PosDef)
    {a : GL n ℂ} (ha : a.val = T) : Sim E a 1 := by
  have := hp.isHermitian.eq
  rw [conjTranspose_cc, twist_mul, hE, ht, transpose_mul, hs, mul_neg, neg_eq_iff_eq_neg] at this
  rw [Sim, ha, this, neg_mul, mul_assoc, hT, mul_neg_one, neg_neg, Units.val_one, one_smul]

lemma sim_conj {a : GL n ℂ} {c} (h : Sim E a c) (d : GL n ℂ) :
    Sim (d.valᵀ * E * d.val) (d⁻¹ * a * d) c := by
  let b := d⁻¹ * a * d
  have he : d.val * b.val = a.val * d.val := congrArg Units.val
    (show d * b = a * d by simp [b, mul_assoc])
  change b.valᵀ * _ * b.val = _
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ d.val, he, transpose_mul,
    ← mul_assoc, mul_assoc _ a.valᵀ, mul_assoc _ _ a.val, h, mul_smul_comm, smul_mul_assoc]

lemma repolarize {L : Subgroup (GL (Idx g) ℂ)}
    (hr : DefinedOver ℚ (L : Set (GL (Idx g) ℂ))) (hl : L ≤ gsp g)
    {z} (hz : ∀ s, z s ∈ L) (hzr : twist cc (z deligneI) = z deligneI)
    {u} (hu : u ∈ L) (huc : u⁻¹ * twist cc u ∈ subgroupCenter L)
    {T} (hv : Valid T ∨ Valid (-T))
    (he : ∀ s, (u * z s * u⁻¹).val = hMatrix (cx T) s) :
    ∃ d, IsRationalPoint ℚ d ∧
      (∀ a ∈ L, IsGSp (d * a * d⁻¹)) ∧
      ∃ τ : Mat g, IsSiegel τ ∧ conjH d z = symH τ := by
  obtain ⟨ht, E, hE, hs, hp, hsim⟩ := sign hv
  obtain ⟨c, hc⟩ := hsim _ (hl hu)
  have hi := he deligneI
  rw [HMatrix.I_eval] at hi
  let S := structureMat z
  have ha : (z deligneI).val = cx S := (cx_re (congrArg Units.val hzr)).symm
  have he' : u.val * cx S = cx T * u.val := by
    rw [← ha, ← hi, ← Units.val_mul, ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
  have hs' : cx S = (u⁻¹).val * cx T * u.val := by
    rw [mul_assoc, ← he', ← mul_assoc, Units.inv_mul, one_mul]
  have hs2 : S * S = -1 := by
    apply cx_inj
    rw [cx_mul, cx_neg, cx_one]
    nth_rw 1 [hs']
    rw [mul_assoc, he', ← mul_assoc, mul_assoc _ _ (cx T), ht, mul_neg_one, neg_mul, Units.inv_mul]
  have hi' : Sim E (z deligneI) 1 := by
    have := sim_of_pos ht (cc_cx T) (hE _ (.rat _)) hs hp hi
    simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul, inv_mul_cancel_left] using
      (hc.inv.mul this).mul hc
  obtain ⟨F, hF, hFs, hFp⟩ := approx hr hE hs2 (hz _) ha hi'
    (transported hr hE hs hp hc huc he')
  obtain ⟨d, hd, hdF, τ, hτ, hdτ⟩ := normalize hs2 hFs hFp
  refine ⟨_, hd.inv, ?_, τ, hτ, ?_⟩
  · intro a ham
    obtain ⟨c, hc⟩ := hsim _ (hl ham)
    rw [inv_inv]
    exact ⟨c, hdF ▸ sim_conj (hF.2 a ham c hc) d⟩
  · funext s
    apply Units.ext
    have hez : (z s).val = hMatrix (cx S) s := by
      have h := HMatrix.conj (cx T) u⁻¹ s
      rw [inv_inv, ← hs', ← he, ← Units.val_mul, ← Units.val_mul] at h
      simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h
    rw [symH_val hτ, conjH, Units.val_mul, Units.val_mul, hez, HMatrix.conj, inv_inv, hdτ]

end Polarization

lemma IntoSiegel.repolarize (f : IntoSiegel G x) (d : QRed G) (hy : HodgeMap G y)
    {u} (hu : u ∈ G) (huc : u⁻¹ * twist cc u ∈ subgroupCenter G)
    (he : conjH u y = x) :
    ∃ (r : G →* GL (Idx f.genus) ℂ) (τ : Mat f.genus), Regular r ∧ RationalOn ℚ r ∧
      (∀ a b, r a = r b → f.hom a = f.hom b) ∧
      (∀ a, IsGSp (r a)) ∧ IsSiegel τ ∧ ∀ s, r ⟨_, hy.mem s⟩ = symH τ s := by
  let z := fun s => f.hom ⟨_, hy.mem s⟩
  let a : G := ⟨u, hu⟩
  let b : G := ⟨twist cc u, d.rational _ (.rat _) hu⟩
  have hc : (f.hom a)⁻¹ * twist cc (f.hom a) ∈ subgroupCenter f.hom.range := by
    rw [show twist cc (f.hom a) = f.hom b from f.rat _ (.rat _) u _ _,
      ← map_inv, ← map_mul, mem_subgroupCenter]
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro _ ⟨g, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg f.hom (Subtype.ext ((mem_subgroupCenter.mp huc).2 _ g.property))
  have hr : twist cc (z deligneI) = z deligneI :=
    real_point.mp ((f.rat.of_rat ℝ).isRationalPoint (real_point.mpr hy.real_I))
  obtain ⟨T, hv, ht⟩ := f.hodge
  have eq (s) : (f.hom a * z s * (f.hom a)⁻¹).val = hMatrix (cx T) s := by
    unfold z
    rw [← map_inv, ← map_mul, ← map_mul, ← ht, ← congrFun he s, conjH, extendGL,
      dite_eq_left (G.mul_mem (G.mul_mem hu (hy.mem s)) (G.inv_mem hu))]
    rfl
  have hl : f.hom.range ≤ gsp f.genus := by rintro _ ⟨g, rfl⟩; exact f.sim g
  obtain ⟨c, hc, hg, τ, hτ, he⟩ := Polarization.repolarize (z := z)
    (d.range f.regular f.rat).rational hl (fun s => ⟨_, rfl⟩) hr ⟨a, rfl⟩ hc hv eq
  refine ⟨(MulAut.conj c).toMonoidHom.comp f.hom, τ,
    (regular_const.mul f.regular).mul regular_const, ?_, fun _ _ h => (MulAut.conj c).injective h,
    fun g => hg _ ⟨g, rfl⟩, hτ, fun s => congrFun he s⟩
  intro σ hσ v hv hw
  change twist σ (c * f.hom _ * c⁻¹) = c * _ * _
  rw [twist_mul, twist_mul, twist_inv, hc σ hσ, f.rat σ hσ v hv hw]

open Joint

lemma EmbedsSiegel.block (h : EmbedsSiegel G x) (d : QRed G) (hy : HodgeMap G y)
    {u} (hu : u ∈ G) (huc : u⁻¹ * twist cc u ∈ subgroupCenter G)
    (he : conjH u y = x) :
    ∃ (g : ℕ) (r : G →* GL (Idx g) ℂ) (τ : Mat g), Regular r ∧ RationalOn ℚ r ∧
      Function.Injective r ∧ ⁅r.range, r.range⁆ ≤ gsp g ∧
      IsSiegel τ ∧ ∀ s, r ⟨_, hy.mem s⟩ = symH τ s := by
  classical
  obtain ⟨I, hI, f, hf⟩ := h
  let := Fintype.ofFinite I
  choose r τ hr hq hi hg hs he using fun i => (f i).repolarize d hy hu huc he
  let g := fun i => (f i).genus
  let w := (blockGL (stdSym g)).comp (MonoidHom.pi r)
  refine ⟨_, w, tauSum τ, (regular_blockGL _).comp (regular_pi hr), ?_, ?_, ?_,
    isSiegel_tauSum g τ hs, ?_⟩
  · intro σ hσ a ha hb
    change twist σ (blockGL _ _) = blockGL _ _
    rw [twist_blockGL]
    congr 1
    exact funext (fun i => hq i σ hσ a ha hb)
  · intro a b hab
    apply hf
    funext i
    apply hi i
    exact congrFun (blockGL_injective (stdSym g) hab) i
  · rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator]
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨1, ?_⟩
    rw [Units.val_one, one_smul, J_block]
    dsimp only [w, MonoidHom.comp_apply]
    rw [val_blockGL, transpose_blocks, mul_blocks, mul_blocks]
    congr 1
    funext i
    have hle : (r i).range ≤ gsp _ := by rintro _ ⟨b, rfl⟩; exact hg i b
    apply gsp_der hle
    rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator]
    exact ⟨a, ha, rfl⟩
  · intro s
    apply Units.ext
    dsimp only [w, MonoidHom.comp_apply]
    rw [symH_val (isSiegel_tauSum g τ hs), C_tauSum g τ hs, hMatrix_block, val_blockGL]
    congr 1
    funext i
    rw [MonoidHom.pi_apply, he, symH_val (hs i)]

lemma CentralProj.factor_hom (p : CentralProj G H) (d : QRed G)
    {g : G →* GL l ℂ} (hg : Regular g) (hr : RationalOn ℚ g)
    (h : p.hom.ker ≤ g.ker) :
    ∃ r : H →* GL l ℂ, Regular r ∧ RationalOn ℚ r ∧ ∀ a, r (p.cod a) = g a := by
  let : Affine G := d.closed.affine
  let : Affine H := (p.target d).closed.affine
  obtain ⟨r, hr', he⟩ := p.cod_regular.exists_factor p.cod_surj hg
    (fun _ ha => h (congrArg Subtype.val (p.cod.mem_ker.mp ha)))
  have eq (a) : r (p.cod a) = g a := DFunLike.congr_fun he a
  refine ⟨r, hr', ?_, eq⟩
  intro σ hσ b hb hb'
  obtain ⟨a, rfl⟩ := p.range.ge hb
  let a' : G := ⟨twist σ a.val, d.rational _ hσ a.property⟩
  rw [show (⟨_, hb'⟩ : H) = p.cod a' from Subtype.ext (p.rat σ hσ _ _ _), eq]
  change twist σ (r (p.cod a)) = _
  rw [eq]
  exact hr σ hσ _ _ _

lemma CentralProj.factor (p : CentralProj G H) (q : CentralProj G K)
    (d : QRed G) (h : p.hom.ker ≤ q.hom.ker) :
    ∃ r : CentralProj H K, ∀ a ∈ G, r.proj (p.proj a) = q.proj a := by
  obtain ⟨r, hr, hq, he⟩ := p.factor_hom d q.regular q.rat h
  have ran : r.range = K := by
    apply le_antisymm
    · rintro _ ⟨b, rfl⟩
      obtain ⟨a, rfl⟩ := p.cod_surj b
      exact q.range.le ⟨a, (he a).symm⟩
    · intro c hc
      obtain ⟨a, rfl⟩ := q.range.ge hc
      exact ⟨_, he a⟩
  have cen : r.ker ≤ Subgroup.center H := by
    intro b hb
    obtain ⟨a, rfl⟩ := p.cod_surj b
    have := q.central (show a ∈ q.hom.ker from (he a).symm.trans hb)
    rw [Subgroup.mem_center_iff] at this ⊢
    intro b
    obtain ⟨x, rfl⟩ := p.cod_surj b
    rw [← map_mul, ← map_mul, this x]
  refine ⟨⟨r, hr, hq, ran, cen⟩, fun a ha => ?_⟩
  rw [proj_of_mem _ (p.mem ha), q.proj_of_mem ha, ← he]
  exact congrArg r (Subtype.ext (p.proj_of_mem ha))

lemma Datum.exists_realization (d : Datum G x) (s : AbelianLike G x) :
    ∃ g, Nonempty (Realization G x g) := by
  obtain ⟨m, _, _, H, y, D, ⟨M, -, -, he⟩, h⟩ := s
  obtain ⟨a, ha, hr, he⟩ := realOrbit_symm he
  obtain ⟨u, hu, rfl⟩ := M.right.surj ha
  have hc := M.right.inv_mul_center hu (D.qred.rational cc (.rat _) hu)
    (by rw [M.right.proj_twist D.qred hu, real_point.mp hr])
  let z := conjH u⁻¹ y
  have he' : M.right.push z = M.left.push x := by
    rw [M.right.push_conj D.hodge.mem (H.inv_mem hu), M.right.proj_inv hu, ← he,
      conjH_inv_cancel]
  have hz : HodgeMap H z := M.right.orbit_hodge D.qred D.hodge
    ⟨_, H.inv_mem hu, rfl⟩ (he' ▸ M.left.hodge d.qred d.hodge)
  obtain ⟨g, r, τ, hreg, hr, hi, hder, hs, hτ⟩ := h.block D.qred hz hu hc (conjH_cancel_inv _ _)
  let p : CentralProj H r.range :=
    ⟨r, hreg, hr, rfl, by rw [r.ker_eq_bot hi]; exact bot_le⟩
  have ker : p.hom.ker ≤ M.right.hom.ker := by
    rw [p.hom.ker_eq_bot hi]
    exact bot_le
  obtain ⟨q, hq⟩ := p.factor M.right D.qred ker
  let N : Match G r.range :=
    { index := M.index
      adj := M.adj
      qadj := M.qadj
      left := M.left
      right := q }
  obtain ⟨K, -, -, hs, W, hw⟩ := N.restrict d.qred (p.target D.qred)
    (fun _ ha => hder ha) τ hs fun s => ⟨_, hτ s⟩
  refine ⟨g, ⟨⟨d, K, τ, hs, W, ?_⟩⟩⟩
  funext s
  refine hw _ (d.hodge.mem s) _ (hs.mem s) ?_
  change M.left.proj (x s) = q.proj _
  have : p.proj (z s) = symH τ s := (p.proj_of_mem (hz.mem s)).trans (hτ s)
  rw [← this, hq _ (hz.mem s)]
  exact congrFun he'.symm s

end OAI.NumberTheory.Transcendence.MixedTate.Jets
