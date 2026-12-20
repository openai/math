/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Pulse

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

variable {A}
def len {I} (X Y : A.Land I) (c : A.Chip) := c.P.len (X c) (Y c)

end Atlas
end


section
-- Even if chip support too large for generic legality, use genuinely
-- internal evaluands. Adapts NSA.{HMeasure,REval}.
open HMeasure

variable {I : Obj} (μ : HMeasure I) {f g : I → ℝˢ}

@[internal] def Native (f : I → ℝˢ) : Prop :=
  ∃ f' : I ⟶ᵢ ℝˢ, ∀ i, f i = f' i

lemma Native.unpack (hf : Native f) : ∃ f' : I ⟶ᵢ ℝˢ, f = fun i => f' i :=
  let ⟨_,e⟩ := hf; ⟨_,funext e⟩

lemma eval_monoNative (hf : Native f) (hg : Native g) :
    (∀ i, f i ≤ g i) → heval μ f ≤ heval μ g := by
  obtain ⟨_, rfl⟩ := hf.unpack
  obtain ⟨_, rfl⟩ := hg.unpack
  standardize
  exact fun h => μ.mono_on (fun i _ => h i)

lemma eval_addNative (hf : Native f) (hg : Native g) :
    heval μ (fun i => f i + g i) = heval μ f + heval μ g := by
  obtain ⟨_, rfl⟩ := hf.unpack
  obtain ⟨_, rfl⟩ := hg.unpack
  standardize
  exact μ.eval_add ..

lemma eval_subNative (hf : Native f) (hg : Native g) :
    heval μ (fun i => f i - g i) = heval μ f - heval μ g := by
  obtain ⟨_, rfl⟩ := hf.unpack
  obtain ⟨_, rfl⟩ := hg.unpack
  standardize
  exact μ.eval_sub ..

lemma eval_mulNative (c) (hf : Native f) :
    heval μ (fun i => c * f i) = c * heval μ f := by
  obtain ⟨_, rfl⟩ := hf.unpack
  standardize
  exact μ.eval_mul ..

private theorem bounds_aux (f : I ⟶ᵢ ℝˢ) :
    (mass μ = 0 ∧ heval μ (fun i => f i) = 0) ∨
    (0 < mass μ ∧ ∃ i ∈ supp μ, ∃ j ∈ supp μ,
      mass μ * f i ≤ heval μ (fun i => f i) ∧ heval μ (fun i => f i) ≤ mass μ * f j) := by
  standardize
  rcases μ.mass_nonneg.eq_or_lt with e | e
  · left
    refine ⟨e.symm,?_⟩
    have h : μ.supp = ∅ := Finset.not_nonempty_iff_eq_empty.mp (by rw [μ.supp_nonempty_iff,← e]; simp)
    simp [μ.eval_eq,h]
  · right
    have h := μ.supp_nonempty_iff.mpr e
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image _ f h
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ f h
    refine ⟨e,i,hi,j,hj,?_,?_⟩
    · rw [← μ.eval_const]
      exact μ.mono_on hmin
    · rw [← μ.eval_const]
      exact μ.mono_on hmax

lemma eval_aeqNative {s : ℝˢ} (hm : mass μ ≼ₐ[s] 1)
    (hf : Native f) (hg : Native g) (h : ∀ i ∈ supp μ, f i =ₐ[s] g i) :
    heval μ f =ₐ[s] heval μ g := by
  have : Native (fun i => f i - g i) := by
    obtain ⟨_, rfl⟩ := hf.unpack
    obtain ⟨_, rfl⟩ := hg.unpack
    standardize; exact ⟨_,fun _ => rfl⟩
  obtain ⟨r,e⟩ := this
  have b := bounds_aux μ r
  rw [← funext e, eval_subNative μ hf hg] at b
  rcases b with h0 | ⟨p,i,hi,j,hj,hb⟩
  · trop only [h0]
  · have ei : f i - g i = r i := e i
    have ej : f j - g j = r j := e j
    trop only [ei,ej,p,hb,hm,h i hi,h j hj]

end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}
variable {I : NSA.Obj.{0}}


@[internal] def density (X Y : z.Land p I) (c : z.Cell p) : ℝˢ :=
  ★(Atlas.len X Y c) / c.freq / z.area

@[internal] def vol (X Y : z.Land p I) : ℝˢ :=
  heval (z.cloud p) (z.density X Y)

@[internal] def multiple (I : NSA.Obj.{0}) : ℝˢ :=
  hcard I / (hcard z.L : ℝˢ)

omit [PrismAPI] in
lemma multiple_L : z.multiple z.L = 1 := by unfold multiple; exact div_self (by trop)

lemma density_nonneg (X Y : z.Land p I) (c : z.Cell p) : 0 ≤ z.density X Y c := by
  refine div_nonneg (div_nonneg ?_ (by trop)) (by trop)
  standardize; exact c.P.len_nonneg ..

@[legal] lemma legal_density : Legal (@density _ z) := by legal

@[legal] lemma legal_vol : Legal (@vol _ z) := by
  have e : @vol _ z = fun {p I} (X Y : z.Land p I) =>
      ★[A := z.atlas p, u := z.area](
        A.measure.eval (fun c => Atlas.len X Y c / c.cell.b / u)) := by
    funext p I X Y; standardize; rfl
  rw [e]; legal

variable [fin : HFinite I]

lemma density_all (c : z.Cell p) :
    z.density (I := I) z.sea z.earth c =
      z.multiple I * z.runs (z.countMaster p) * c.height (z.rhythm 8 c) := by
  astd with fin
  let := fin
  rw [Atlas.len,Atlas.sea,Atlas.earth,c.P.len_lanes,c.P.length_crate]

  norm_num [Atlas.Chip.D, Atlas.k, ell]
  have hd : (Module.finrank ℚ fld.K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp


omit [HFinite I] in
lemma vol_constant (hp : z.Has p) {X Y : z.Land p I} {a : ℝˢ}
    (ma : z.G.Mod a) (e : ∀ c, z.density X Y c =ₐ[z.G.v] a) :
    z.vol X Y =ₐ[z.G.v] p.log * a := by
  let := z.mod_cloud hp
  unfold vol
  have h : heval (z.cloud p) (z.density X Y) =ₐ[z.G.v] heval (z.cloud p) (fun _ => a) :=
    eval_aeqNative (s := z.G.v) (f := z.density X Y) (g := fun _ => a)
      (z.cloud p) (z.G.mod_mass (z.cloud p)) (by standardize; exact ⟨_,fun _ => rfl⟩) (by standardize; exact ⟨_,fun _ => rfl⟩) (fun c _ => e c)
  rw [heval_const] at h
  exact h.trans ((z.mass_cloud hp).mul_right ma)

lemma vol_all (hp : z.Has p) (mi : z.G.Mod (z.multiple I)) :
    z.vol (I := I) (p := p) z.sea z.earth =ₐ[z.G.v] (2*z.bar) * (z.multiple I * z.wideMaster) := by
  rw [show (2*z.bar) * (z.multiple I * z.wideMaster) =
    p.log * (z.multiple I * (z.wideMaster / p.log) * (2*z.bar)) by
      have := p.log_pos.ne'; field_simp]
  refine z.vol_constant hp (by trop) fun c => ?_
  rw [density_all]
  have e := z.beats_full p c
  exact (((z.run_master p).2).mul_left mi).mul e (by trop) (by trop)

end Params
end OAI.NumberTheory.RankCircuits.Square
