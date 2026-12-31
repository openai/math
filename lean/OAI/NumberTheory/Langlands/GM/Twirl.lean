module

public import OAI.NumberTheory.Langlands.GM.Roots
public import OAI.NumberTheory.Langlands.GM.AdExp

/-!
# Action of a Cartan normalizer element on the lattice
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


abbrev Whirl (G : Subgroup Aˣ) := Weight G ≃+ Weight G
variable {θ φ : Whirl G} {a b : (Matrix ι ι ℂ)ˣ}

def hPre (θ : Whirl G) (z : Ht G) := z.comp θ.toAddMonoidHom
def tPre (θ : Whirl G) (t : Tor G) := t.compAddMonoidHom θ.toAddMonoidHom

@[simp] lemma hPre_apply (θ : Whirl G) (z : Ht G) (w) : hPre θ z w = z (θ w) := rfl
@[simp] lemma tPre_apply (θ : Whirl G) (t : Tor G) (w) : tPre θ t w = t (θ w) := rfl

structure Twirl (a : Aˣ) (θ : Whirl G) : Prop where
  mem : a ∈ G
  ad : ∀ z : Ht G, adG a (dHt (hPre θ z)) = dHt z

namespace Twirl

lemma unique (h : Twirl a θ) (h' : Twirl a φ) : θ = φ :=
  AddEquiv.ext fun w => wt_ext_ht fun z => DFunLike.congr_fun
    (dHt_injective <| (adG a).injective <| (h.ad z).trans (h'.ad z).symm) w

lemma inv_ad (h : Twirl a θ) (z) : adG a⁻¹ (dHt z) = dHt (hPre θ z) := by
  rw [adG_inv, AlgEquiv.symm_apply_eq]; exact (h.ad z).symm

lemma inv (h : Twirl a θ) : Twirl a⁻¹ θ.symm := by
  refine ⟨G.inv_mem h.mem, fun z => ?_⟩
  rw [h.inv_ad]
  congr 1
  exact AddMonoidHom.ext fun w => by simp

lemma one (G : Subgroup Aˣ) : Twirl 1 (AddEquiv.refl (Weight G)) :=
  ⟨G.one_mem, fun z => adG_one (dHt z)⟩

lemma mul (h : Twirl a θ) (h' : Twirl b φ) : Twirl (a*b) (φ.trans θ) := by
  refine ⟨G.mul_mem h.mem h'.mem, fun z => ?_⟩
  change adG _ (dHt (hPre φ (hPre θ z))) = _
  rw [adG_mul, h'.ad, h.ad]

lemma tor (h : Twirl a θ) (t : Tor G) :
    torPoint t * a = a * torPoint (tPre θ t) := by
  obtain ⟨z, rfl⟩ := expTor_surjective t
  change _ = a * torPoint (expTor (hPre θ z))
  rw [torPoint_exp, torPoint_exp, ← h.ad z, adG_apply, uexp_conj]
  group

lemma ray (h : Twirl a θ) (hx : Ray α X) : Ray (θ α) (adG a X) := by
  refine ⟨hx.tan.conj h.mem, Shift.iff_dHt.mpr fun z => ?_⟩
  rw [← h.ad z, ← map_mul, ← map_mul, ← map_sub, Shift.iff_dHt.mp hx.shift,
    map_smul, hPre_apply]

lemma root (h : Twirl a θ) (ha : Root α) : Root (θ α) := by
  obtain ⟨X,hx,hne⟩ := ha.vector
  exact (h.ray hx).root (by simpa using θ.injective.ne ha.ne)
    (by simpa using (adG a).injective.ne hne)

end Twirl

lemma exists_twirl (h : HasCut G) (ha : a ∈ G)
    (hd : ∀ z : Ht G, (adG a⁻¹ (dHt z)).IsDiag) : ∃ θ : Whirl G, Twirl a θ := by
  choose f hf using fun z => h.exists_ht ((h.tangent_ht z).conj (G.inv_mem ha)) (hd z)
  have col (j) : ∃ i, a.val i j ≠ 0 := by
    by_contra! h'
    simpa [mul_apply, h'] using congrFun (congrFun (Units.inv_mul a) j) j
  have row (i) : ∃ j, a.val i j ≠ 0 := by
    by_contra! h'
    simpa [mul_apply, h'] using congrFun (congrFun (Units.mul_inv a) i) i
  have entry (z : Ht G) (i j) (hne : a.val i j ≠ 0) : z (eps G i) = f z (eps G j) := by
    have e : dHt z * a.val = a.val * dHt (f z) := by
      rw [hf, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, inv_inv]
    have e' := congrFun (congrFun e i) j
    simp only [dHt_eq, diagonal_mul, mul_diagonal] at e'
    exact mul_right_cancel₀ hne (e'.trans (mul_comm ..))
  have aux (w : Weight G) : ∃ v, ∀ z : Ht G, z v = f z w := by
    obtain ⟨m, rfl⟩ := wtInt_surjective G w
    choose i hi using col
    exact ⟨∑ j, m j • eps G (i j), fun z => by simp [wtInt_sum, fun j => entry z _ _ (hi j)]⟩
  choose g hg using aux
  let p : Weight G →+ Weight G :=
    ⟨⟨g, wt_ext_ht fun z => by simp [hg]⟩, fun _ _ => wt_ext_ht fun z => by simp [hg]⟩
  have sur : Function.Surjective p := by
    choose j hj using row
    have hp (i) : p (eps G (j i)) = eps G i :=
      wt_ext_ht fun z => (hg _ z).trans (entry z _ _ (hj i)).symm
    intro w
    obtain ⟨m, rfl⟩ := wtInt_surjective G w
    exact ⟨∑ i, m i • eps G (j i), by simp [hp, wtInt_sum]⟩
  have inj := OrzechProperty.injective_of_surjective_endomorphism p.toIntLinearMap sur
  let θ := AddEquiv.ofBijective p ⟨inj,sur⟩
  refine ⟨θ, ha, fun z => ?_⟩
  have : hPre θ z = f z := AddMonoidHom.ext fun w => hg w z
  rw [this, hf]
  exact (adG a).apply_symm_apply _

lemma HasCut.trace_height (hc : HasCut G) (z : Ht G) (w) :
    (dHt (htOf w) * dHt z).trace = z w := by
  have e := dHt_injective (hc.dHt_diag (hc.tangent_ht z) (by rw [dHt_eq]; exact isDiag_diagonal _))
  conv_rhs => rw [← e]
  rw [dHt_of, dHt_eq, diagonal_mul_diagonal, trace_diagonal]
  simp [htDiag, Rat.smul_def]

lemma Twirl.wdot_map (h : Twirl a θ) (hc : HasCut G) (u w) :
    wdot (θ u) (θ w) = wdot u w := by
  have e1 := hc.trace_height (hPre θ (htOf (θ u))) w
  have e2 := hc.trace_height (hPre θ.symm (htOf w)) (θ u)
  rw [← h.inv_ad, hPre_apply, htOf_apply] at e1
  rw [← h.inv.inv_ad, inv_inv, hPre_apply, AddEquiv.symm_apply_apply, htOf_apply, wdot_comm w,
    trace_mul_comm] at e2
  apply Rat.cast_injective (α := ℂ)
  rw [← e1, ← e2]
  conv_lhs => rw [← trace_units_conj a]
  change (adG a _).trace = _
  rw [map_mul, adG_inv, AlgEquiv.apply_symm_apply]

lemma Twirl.ad_height (h : Twirl a θ) (hc : HasCut G) (w) :
    adG a (dHt (htOf w)) = dHt (htOf (θ w)) := by
  have : hPre θ (htOf (θ w)) = htOf w :=
    AddMonoidHom.ext fun v => by simp [htOf_apply, h.wdot_map hc]
  rw [← this, h.ad]
