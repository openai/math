module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalProbe
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalElliptic
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp
import Mathlib.GroupTheory.DoubleCoset

/-!
# Principal series geometry

* Smoothness and admissibility
* Double coset sections and elliptic trace
* Open-cell Jacquet line and Whittaker coinvariant bound
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

variable {q : Primes}

theorem ps_smooth (α β : X q) : (PS α β).IsSmooth := by
  intro f
  have h : ∀ᶠ x in 𝓝 1, ∀ k ∈ K q, f.val (k*x) = f.val k := by
    refine (co_K q).isCompact.eventually_forall_of_forall_eventually fun k _ => ?_
    have lc := f.property.1
    filter_upwards [(lc.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1,k),
      (lc.comp_continuous continuous_snd).eventually_eq (1,k)] with ⟨x,g⟩ h h'
    exact h.trans (by simpa using h'.symm)
  filter_upwards [h] with x hx
  refine Subtype.ext (funext fun g => ?_)
  obtain ⟨b,hb,k,hk,rfl⟩ := iwasawa q g
  rw [ps_eval_ρ, mul_assoc, ps_eval_B f ⟨b,hb⟩, ps_eval_B f ⟨b,hb⟩,hx k hk]

variable {α β : X q} {H : Subgroup (GLq q)}

private theorem lc_right {V : Type*} (f : GLq q → V)
    (hf : ∀ᶠ h in 𝓝 1, ∀ g, f (g*h) = f g) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have t : Tendsto (fun x => g⁻¹*x) (𝓝 g) (𝓝 1) := by
    have c : Continuous (fun x => g⁻¹*x) := by fun_prop
    simpa using c.tendsto g
  filter_upwards [t.eventually hf] with x hx
  simpa using hx g

private abbrev DQ (H : Subgroup (GLq q)) := DoubleCoset.Quotient (B q : Set (GLq q)) H
private abbrev dq (H : Subgroup (GLq q)) := DoubleCoset.mk (B q) H

private theorem dq_left (H : Subgroup (GLq q)) {b} (hb : b ∈ B q) (g) :
    dq H (b*g) = dq H g :=
  ((DoubleCoset.eq ..).mpr ⟨b,hb,1,H.one_mem,by simp⟩).symm

private theorem dq_right {h} (hh : h ∈ H) (g) : dq H (g*h) = dq H g :=
  ((DoubleCoset.eq ..).mpr ⟨1,(B q).one_mem,h,hh,by simp⟩).symm

private theorem lc_dq (ho : IsOpen (H : Set (GLq q))) : IsLocallyConstant (dq H) := by
  apply lc_right
  filter_upwards [ho.mem_nhds H.one_mem] with h hh
  exact dq_right hh

private theorem finite_dq (ho : IsOpen (H : Set (GLq q))) : Finite (DQ H) := by
  have := isCompact_iff_compactSpace.mp (co_K q).isCompact
  have fin := ((lc_dq ho).comp_continuous
    (continuous_subtype_val (p := (· ∈ K q)))).range_finite
  refine Set.finite_univ_iff.mp (fin.subset fun d _ => ?_)
  have hd := DoubleCoset.out_eq' d
  obtain ⟨b,hb,k,hk,e⟩ := iwasawa q d.out
  exact ⟨⟨k,hk⟩,(dq_left H hb k).symm.trans (e ▸ hd)⟩

private theorem fixed_val {f : PS α β} (hf : f ∈ (PS α β).Fixed H) {h} (hh : h ∈ H)
    (g) : f.val (g*h) = f.val g :=
  congrArg (psEval _ _ g) (hf ⟨h,hh⟩)

theorem ps_adm (α β : X q) : (PS α β).IsAdm where
  smooth := ps_smooth _ _
  finite H ho := by
    have := finite_dq ho
    let ev := LinearMap.pi fun d : DQ H =>
      psEval α β d.out ∘ₗ ((PS α β).Fixed H).subtype
    refine Module.Finite.of_injective ev ((injective_iff_map_eq_zero ev).mpr
      fun f hf => Subtype.ext (Subtype.ext (funext fun g => ?_)))
    let d := dq H g
    obtain ⟨b,hb,h,hh,e⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' d)
    have hz : f.val.val d.out = 0 := congrFun hf d
    rw [e, fixed_val f.property hh, ps_eval_B _ ⟨b,hb⟩, hz,mul_zero]
    rfl

/-! ### Sections -/

private theorem sections (ho : IsOpen (H : Set (GLq q)))
    (χ : SmChar H) (S : Set (GLq q)) (hu : S.InjOn (dq H))
    (he : ∀ s ∈ S, ∀ (b : B q) (h : H), b.val * s = s * h.val → psChar α β b = χ h) :
    ∃ f : PS α β, (∀ s ∈ S, f.val s = 1) ∧
      (∀ g, f.val g ≠ 0 → dq H g ∈ dq H '' S) ∧ f ∈ Project.space (PS α β) χ := by
  classical
  let rel (g) (c) : Prop :=
    ((∃ s ∈ S, ∃ (b : B q) (h : H), g = b.val * s * h.val ∧ c = psChar α β b * χ h) ∨
     (dq H g ∉ dq H '' S ∧ c = 0))
  have ex g : ∃ c, rel g c := by
    by_cases hm : dq H g ∈ dq H '' S
    · obtain ⟨s,hs,eq⟩ := hm
      obtain ⟨b,hb,h,hh,e⟩ := (DoubleCoset.eq ..).mp eq
      exact ⟨_,.inl ⟨s,hs,⟨b,hb⟩,⟨h,hh⟩,e,rfl⟩⟩
    · exact ⟨0,.inr ⟨hm,rfl⟩⟩
  choose f hf using ex
  have val {s} (hs : s ∈ S) (b : B q) (h : H) :
      f (b.val * s * h.val) = psChar α β b * χ h := by
    rcases hf (b.val * s * h.val) with ⟨t,ht,d,k,e,v⟩|⟨n,_⟩
    · have st := congrArg (dq H) e
      rw [dq_right h.property, dq_right k.property, dq_left H b.property, dq_left H d.property] at st
      obtain rfl := hu hs ht st
      have hh := he _ hs (d⁻¹*b) (k*h⁻¹) (by
        change (d.val)⁻¹ * b.val * s = s * (k.val * (h.val)⁻¹)
        rw [mul_assoc,inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, ← e]
        group)
      rw [v, show b = d * (d⁻¹*b) by group, map_mul,hh,mul_assoc, ← map_mul,inv_mul_cancel_right]
    · exact (n ⟨s,hs,by rw [dq_right h.property, dq_left H b.property]⟩).elim
  have supp g (hn : f g ≠ 0) : dq H g ∈ dq H '' S := by
    rcases hf g with ⟨s,hs,b,h,rfl,_⟩|⟨_,v⟩
    · rw [dq_right h.property,dq_left H b.property]
      exact Set.mem_image_of_mem _ hs
    · exact (hn v).elim
  have left (b : B q) g : f (b.val * g) = psChar α β b * f g := by
    rcases hf g with ⟨s,hs,d,h,rfl,v⟩|⟨n,v⟩
    · rw [v, ← mul_assoc, ← mul_assoc, ← Subgroup.coe_mul,val hs, map_mul,mul_assoc]
    · rw [v,mul_zero]
      by_contra hn
      exact n (by rw [← dq_left H b.property g]; exact supp _ hn)
  have right (h : H) g : f (g * h.val) = χ h * f g := by
    rcases hf g with ⟨s,hs,d,k,rfl,v⟩|⟨n,v⟩
    · rw [v, mul_assoc, ← Subgroup.coe_mul,val hs,map_mul, ← mul_assoc,mul_comm _ (χ h)]
    · rw [v,mul_zero]
      by_contra hn
      exact n (by rw [← dq_right h.property g]; exact supp _ hn)
  refine ⟨⟨f, lc_right f ?_, left⟩, fun s hs => ?_, supp,
    fun h => Subtype.ext (funext (right h))⟩
  · have op := ho.isOpenMap_subtype_val _ (χ.lc.isOpen_fiber 1)
    filter_upwards [op.mem_nhds ⟨1,map_one χ,rfl⟩]; rintro _ ⟨h,hh,rfl⟩ g
    rw [right, show χ h = 1 from hh, one_mul]
  · change f s = 1
    simpa using val hs 1 1

private theorem section_one (ho : IsOpen (H : Set (GLq q))) (χ : SmChar H) (s)
    (he : ∀ (b : B q) (h : H), b.val * s = s * h.val → psChar α β b = χ h) :
    ∃ f : PS α β, f.val s = 1 ∧
      (∀ g, f.val g ≠ 0 → ∃ (b : B q) (h : H), g = b.val * s * h.val) ∧
      f ∈ Project.space (PS α β) χ := by
  obtain ⟨f,hf,supp,hχ⟩ := sections ho χ {s} (by simp)
    (α := α) (β := β) (by simpa using he)
  refine ⟨f,hf s rfl, fun g hn => ?_, hχ⟩
  obtain ⟨_,rfl : _ = _,e⟩ := supp g hn
  obtain ⟨b,hb,h,hh,e⟩ := (DoubleCoset.eq ..).mp e
  exact ⟨⟨_,hb⟩,⟨_,hh⟩,e⟩

theorem ps_cut (f : PS α β) (hf : f.val 1 = 0) :
    ∀ᶠ x in cocompact ℚ_[q], f.val (w q * n q x) = 0 := by
  have lt := (G2.continuous_l ℚ_[q]).tendsto 0
  rw [AddChar.map_zero_eq_one] at lt
  have t : Tendsto Inv.inv (cocompact ℚ_[q]) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  filter_upwards [(lt.comp t).eventually (f.property.1.eventually_eq 1),
    (isCompact_singleton (x := (0:ℚ_[q]))).compl_mem_cocompact] with x hx hn
  have b : w q * n q x * (l q x⁻¹)⁻¹ ∈ B q := by
    rw [G2.mem_B, ← AddChar.map_neg_eq_inv]
    simp [Matrix.mul_apply,Fin.sum_univ_two,show x ≠ 0 from hn]
  change f.val (l q x⁻¹) = _ at hx
  simpa [hx,hf] using ps_eval_B f ⟨_,b⟩ (l q x⁻¹)

theorem Principal.assemblyStep : Principal where
  ps_adm := GLq.ps_adm
  open_cut := ps_cut
  exists_sec {q α β} H ho χ hc he := by
    have hs (b : B q) (h : H) (e : b.val * 1 = 1 * h.val) : psChar α β b = χ h := by
      rw [mul_one,one_mul] at e
      exact (he b (e.symm ▸ h.property)).trans (congrArg χ (Subtype.ext e))
    obtain ⟨f,hf,supp,hχ⟩ := section_one ho ⟨χ,hc⟩ 1 hs
    refine ⟨f,hf,fun g hn => ?_,hχ⟩
    obtain ⟨b,h,rfl⟩ := supp g hn
    exact ⟨b,by simp⟩
  exists_const {q α β} H ho S hr he := by
    have hu : S.InjOn (dq H) := by
      intro s hs t ht e
      obtain ⟨b,hb,h,hh,e⟩ := (DoubleCoset.eq ..).mp e
      have : (⟨s,hs⟩ : S) = ⟨t,ht⟩ :=
        (hr t).unique ⟨⟨_,hb⟩,⟨_,hh⟩,e⟩ ⟨1,1,by simp⟩
      exact congrArg Subtype.val this
    obtain ⟨f,hf,_,hχ⟩ := sections ho 1 S hu (α := α) (β := β)
      (fun s hs b h e => he ⟨s,hs⟩ b (by simp [mul_assoc,e]))
    refine ⟨f,(Rep.mem_Fixed _).mpr (fun g hg => ?_),fun s => hf _ s.property⟩
    exact (hχ ⟨g,hg⟩).trans (one_smul ℂ _)

/-! ### Elliptic trace -/

private theorem mask (α β : X q) (ho : IsOpen (H : Set (GLq q))) (c : DQ H → ℂ) :
    ∃ T : Module.End ℂ ((PS α β).Fixed H),
      ∀ f x, psEval α β x (T f) = c (dq H x) * psEval α β x f := by
  let g (f : (PS α β).Fixed H) : PS α β :=
    ⟨fun x => c (dq H x) * f.val.val x,
      ((lc_dq ho).comp c).mul f.val.property.1,
      fun b x => by dsimp only; rw [dq_left H b.property,ps_eval_B,mul_left_comm]⟩
  have mem f : g f ∈ (PS α β).Fixed H := by
    refine (Rep.mem_Fixed _).mpr (fun h hh => Subtype.ext (funext fun x => ?_))
    rw [ps_eval_ρ]
    dsimp only [g]
    rw [dq_right hh, fixed_val f.property hh]
  refine ⟨⟨⟨fun f => ⟨_,mem f⟩, fun f h => ?_⟩,fun a f => ?_⟩,fun _ _ => rfl⟩
  · exact Subtype.ext (Subtype.ext (funext fun _ => mul_add ..))
  · exact Subtype.ext (Subtype.ext (funext fun _ => mul_left_comm ..))

theorem ps_cosetTrace (α β : X q) (hc : H.IsCO) {g} (hg : EllipticCoset g H) :
    (PS α β).cosetTrace g H = 0 := by
  classical
  have := finite_dq hc.isOpen
  let := Fintype.ofFinite (DQ H)
  let E := (PS α β).cosetEnd g H
  choose T hT using fun d => mask α β hc.isOpen (fun e => if d = e then 1 else 0)
  have dec : ∑ d, T d = 1 := by
    refine LinearMap.ext fun f => Subtype.ext (ps_ext fun x => ?_)
    simp only [LinearMap.sum_apply,Submodule.coe_sum,map_sum,hT,Module.End.one_apply]
    simp
  change LinearMap.trace ℂ _ E = 0
  rw [← one_mul E, ← dec,Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro d _
  have idem : T d * T d = T d := by
    refine LinearMap.ext fun f => Subtype.ext (ps_ext fun x => ?_)
    rw [Module.End.mul_apply,hT,hT]
    split <;> simp
  suffices zero : T d * (E * T d) = 0 by
    rw [← idem,mul_assoc,LinearMap.trace_mul_comm,mul_assoc,zero,map_zero]
  refine LinearMap.ext fun f => Subtype.ext (ps_ext fun x => ?_)
  rw [Module.End.mul_apply,Module.End.mul_apply,hT,
    show psEval α β x ((0 : Module.End ℂ ((PS α β).Fixed H)) f) = 0 from rfl]
  split
  case isFalse => simp
  case isTrue hx =>
    rw [one_mul,Rep.coe_cosetEnd]
    apply apply_avg_of_const (ps_smooth α β) hc.isCompact
    intro y hy
    rw [psEval_ρ,psEval_ρ,hT]
    suffices hne : d ≠ dq H (x*y*g) by simp [hne]
    rw [hx, ← dq_right hy x]
    intro eq
    obtain ⟨b,hb,h,hh,e⟩ := (DoubleCoset.eq ..).mp eq
    apply hg _ (inv_mem hh) (x*y)
    rw [← mul_assoc,e,mul_inv_cancel_right,mul_inv_cancel_right]
    exact hb

/-! ### Open cell line -/

theorem psEval_one_n (x) (f : PS α β) :
    psEval α β 1 ((PS α β).ρ (n q x) f) = psEval α β 1 f := by
  rw [psEval_eval, ← mul_one (n q x),psEval_n]

theorem ps_cell_ext {f g : PS α β} (he : psEval α β 1 f = psEval α β 1 g)
    (hw : ∀ x, psEval α β (w q * n q x) f = psEval α β (w q * n q x) g) : f = g := by
  refine ps_ext fun x => ?_
  by_cases hx : x ∈ B q
  · rw [← mul_one x, psEval_B ⟨x,hx⟩, he, ← psEval_B]
  obtain ⟨b,hb,t,rfl⟩ := G2.bruhat x hx
  rw [mul_assoc, psEval_B ⟨b,hb⟩, hw t, ← psEval_B]

open Classical in
private def Form (y : ℚ_[q]) (s : ℤ) (f : PS α β) : Prop :=
  psEval α β 1 f = 0 ∧
  ∀ x, psEval α β (w q * n q x) f =
    (if x ∈ disk q s then ψ q (y*x) else 0) * psEval α β (w q) f

private theorem Form.zero {y s} {f : PS α β} (hf : Form y s f)
    (h : psEval α β (w q) f = 0) : f = 0 :=
  ps_cell_ext (by rw [hf.1, map_zero]) (fun x => by rw [hf.2,h,mul_zero,map_zero])

private theorem Form.multiple {y s} {f g : PS α β}
    (hf : Form y s f) (hg : Form y s g) (hne : f ≠ 0) :
    ∃ c : ℂ, g = c • f := by
  have hw : psEval α β (w q) f ≠ 0 := fun e => hne (hf.zero e)
  let c := psEval α β (w q) g / psEval α β (w q) f
  have e : c * psEval α β (w q) f = _ := div_mul_cancel₀ _ hw
  exact ⟨c, ps_cell_ext (by rw [map_smul,hf.1,hg.1,smul_zero]) (fun x => by
    rw [map_smul,hf.2,hg.2,smul_eq_mul,mul_left_comm c,e])⟩

private theorem eventually_form {f : PS α β} (hf : psEval α β 1 f = 0) (y) :
    ∀ᶠ s in atBot, Form y s (nav _ y s f) := by
  obtain ⟨C,hc,h⟩ := mem_cocompact.mp (ps_cut f hf)
  filter_upwards [large_disk hc] with s hs
  constructor
  · exact apply_nav (ps_smooth _ _) _ fun x _ => by rw [psEval_one_n,hf,smul_zero]
  intro x
  split
  · rename_i hx
    rw [← psEval_ρ,n_nav _ _ hx,map_smul, smul_eq_mul]
  · rename_i hx
    rw [zero_mul]
    refine apply_nav (ps_smooth _ _) _ fun t ht => ?_
    rw [smul_zero,psEval_ρ,mul_assoc, ← AddChar.map_add_eq_mul]
    exact @h (x+t) (fun e => hx (((disk q s).add_mem_cancel_right ht).mp (hs e)))

private theorem open_multiple {f g : PS α β}
    (hf : psEval α β 1 f = 0) (hg : psEval α β 1 g = 0) {y} (hne : coin _ y f ≠ 0) :
    ∃ c : ℂ, coin _ y g = c • coin _ y f := by
  obtain ⟨s,hf,hg⟩ := ((eventually_form hf y).and (eventually_form hg y)).exists
  have h := ps_smooth α β
  obtain ⟨c,e⟩ := hf.multiple hg (fun e => hne (by rw [← coin_nav h y s,e,map_zero]))
  exact ⟨c, by rw [← coin_nav h y s g,e,map_smul,coin_nav h]⟩

theorem closed_multiple {x z} (hx : closedEval α β x = 0) (hz : closedEval α β z = 0)
    (hne : x ≠ 0) : ∃ c : ℂ, z = c • x := by
  obtain ⟨f,rfl⟩ := j_surj _ x
  obtain ⟨g,rfl⟩ := j_surj _ z
  exact open_multiple (f := f) (g := g) hx hz (y := 0) hne

private theorem whitt_open (z : NCoin (PS α β) 1) :
    ∃ f, psEval α β 1 f = 0 ∧ coin _ 1 f = z := by
  obtain ⟨x,hx⟩ := NormedField.exists_lt_norm ℚ_[q] 1
  obtain ⟨g,rfl⟩ := coin_surj _ _ z
  refine ⟨(ψ q x - 1)⁻¹ • ((PS α β).ρ (n q x) g - g),
    by rw [map_smul,map_sub,psEval_one_n,sub_self,smul_zero], ?_⟩
  rw [map_smul,map_sub,coin_n,one_mul,inv_smul_eq_iff₀,sub_smul,one_smul]
  rwa [sub_ne_zero,Ne,ψ_one,not_le]

theorem whitt_multiple {x : NCoin (PS α β) 1} (hx : x ≠ 0) (z : NCoin (PS α β) 1) :
    ∃ c : ℂ, z = c • x := by
  obtain ⟨f,hf,rfl⟩ := whitt_open x
  obtain ⟨g,hg,rfl⟩ := whitt_open z
  exact open_multiple hf hg hx

variable {m : ℕ}

open ProbeDepth

private theorem char_w (hp : ProbeDepth (iner q β) (iner q α) m) (b : B q)
    (h : K0 q m) (he : b.val * w q = w q * h.val) : psChar α β b = hp.char h := by
  obtain ⟨ht,hb⟩ := B_K_norm b (by
    rw [← mul_inv_cancel_right b.val (w q), he]
    exact mul_mem (mul_mem (w_mem_K q) (K0_le _ _ h.property)) (inv_mem (w_mem_K q)))
  have hd : b.val.det = h.val.det := by
    apply_fun Matrix.GeneralLinearGroup.det at he
    simpa only [map_mul,G2.det_w,one_mul,mul_one] using he
  have ht' : tl q b = lowerRight hp.pos h := by
    ext
    rw [G2.val_tl]
    change b.val 0 0 = h.val 1 1
    apply_fun (fun g : GLq q => g 0 1) at he
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using he
  rw [psChar_apply,char_eq, ← hd, ← ht',det_B,map_mul,SmChar.div_apply,
    byUnit_iner _ ht, byUnit_iner _ ht, byUnit_iner _ hb,
    ν_apply,(ordq_zero ..).mpr ht,zpow_zero]
  field_simp

private theorem bucket (hp : ProbeDepth (iner q β) (iner q α) m) :
    ∃ f ∈ hp.probe (PS α β), psEval α β 1 f = 0 ∧ psEval α β (w q) f = 1 ∧
      ∀ x, 1 < ‖x‖ → psEval α β (w q * n q x) f = 0 := by
  obtain ⟨f,hw,supp,hf⟩ := section_one (co_K0 ..).isOpen _ _ (char_w hp)
  have hbot (g) (hn : psEval α β g f ≠ 0) : ‖g 1 1‖ ≤ ‖g 1 0‖ := by
    obtain ⟨b,h,rfl⟩ := supp g hn
    have hb := (G2.mem_B ..).mp b.property
    have h0 := norm_I_00 _ _ (K0_anti q hp.pos h.property)
    have h1 := ((mem_K ..).mp (K0_le _ _ h.property)).1 0 1
    simpa [Matrix.mul_apply,Fin.sum_univ_two,hb,h0] using
      mul_le_of_le_one_right (norm_nonneg (b.val 1 1)) h1
  exact ⟨f,hf, by by_contra hn; exact (zero_lt_one (α := ℝ)).not_ge (by simpa using hbot _ hn),hw,
    fun x hx => by by_contra hn; exact hx.not_ge (by simpa using hbot _ hn)⟩

private theorem bucket_U {f : PS α β} (hw : psEval α β (w q) f = 1)
    (hs : ∀ x, 1 < ‖x‖ → psEval α β (w q * n q x) f = 0) :
    psEval α β (w q) (U (PS α β) f) = β (πq q) := by
  rw [U_apply,map_sum,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [psEval_ρ,Fin.val_zero,Nat.cast_zero,AddChar.map_zero_eq_one,one_mul,G2.w_a,
      psEval_d,hw,mul_one]
  intro i _ hi
  let x : ℚ_[q] := (πq q)⁻¹.val * i.val
  have e := G2.a_n (πq q) x
  rw [(πq q).mul_inv_cancel_left] at e
  have hx : 1 < ‖x‖ := by
    rw [norm_mul,norm_ordq,ordq_inv,ordq_πq,zpow_neg,zpow_one,norm_rep hi,mul_one]
    exact (one_lt_inv₀ (r_pos q)).mpr (r_lt q)
  rw [psEval_ρ, ← e, ← mul_assoc,G2.w_a,mul_assoc,psEval_d,hs x hx,mul_zero]

/-- Nonzero generator of the open Jacquet line and its character. -/
theorem ps_open (α β : X q) :
    ∃ x, closedEval α β x = 0 ∧ x ≠ 0 ∧
      ∀ u, A (PS α β) u x = β u • x := by
  obtain ⟨m,hp⟩ := exists_probeDepth (iner q β) (iner q α)
  obtain ⟨f,hf,h0,hw,hs⟩ := bucket hp
  let x := j (PS α β) f
  have hker : closedEval α β x = 0 := h0
  have hx : x ≠ 0 := by
    intro e
    rw [hp.j_eq_zero (ps_smooth _ _) hf e,map_zero] at hw
    exact zero_ne_one hw
  have step : A (PS α β) (πq q) x = β (πq q) • x := by
    obtain ⟨c,e⟩ := closed_multiple (z := A _ (πq q) x) hker
      (by rw [closedEval_A,hker,mul_zero]) hx
    have ef := hp.j_inj (ps_smooth _ _) (hp.U_mem hf) ((hp.probe _).smul_mem c hf)
      (by rw [map_smul,j_U]; exact e)
    have he := bucket_U hw hs
    rw [ef,map_smul,hw,smul_eq_mul,mul_one] at he
    exact he ▸ e
  refine ⟨x,hker,hx,units_induction (fun u => hp.A_uq hf u) step ?_ ?_⟩
  · apply_fun A (PS α β) (πq q)⁻¹ at step
    rw [← Module.End.mul_apply, ← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,
      map_smul] at step
    rw [map_inv β,eq_inv_smul_iff₀ (SmChar.ne_zero _ _)]
    exact step.symm
  · intro s t is it
    rw [map_mul,Module.End.mul_apply,it,map_smul,is,smul_comm,map_mul,mul_smul]

theorem ps_flag (α β : X q) : JacFlag (PS α β) α β (closedEval α β) where
  central := ps_central α β
  top := closedEval_A
  bot u x hx := by
    obtain ⟨y,hy,hn,he⟩ := ps_open α β
    obtain ⟨c,rfl⟩ := closed_multiple hy hx hn
    rw [map_smul,he,smul_comm]

theorem ps_jac_emb (α β : X q) :
    ∃ t : Jac (PS α β) →ₗ[ℂ] (ℂ × ℂ), Function.Injective t := by
  obtain ⟨y,hy,hn,_⟩ := ps_open α β
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  refine ⟨(closedEval _ _).prod f, (injective_iff_map_eq_zero _).mpr fun x hx => ?_⟩
  have hz : f x = 0 := congrArg Prod.snd hx
  obtain ⟨c,rfl⟩ := closed_multiple hy (show closedEval α β x = 0 from congrArg Prod.fst hx) hn
  rw [map_smul,hf,smul_eq_mul,mul_one] at hz
  rw [hz,zero_smul]

variable {π : Rep.{0} ℂ (GLq q)}

theorem via_flag (h : Generic π) {g : π.Hom' (PS α β)} (hg : g ≠ 0) :
    JacFlag π α β (closedEval α β ∘ₗ jMap g) :=
  (ps_flag α β).pull h.smooth (ps_smooth _ _) g (h.irred.injective hg)

theorem Occurs.flag (p : Occurs π α β) (h : Generic π) :
    ∃ f, JacFlag π α β f := by
  obtain ⟨_,hg⟩ := p
  exact ⟨_,via_flag h hg⟩

theorem Generic.jac_emb (h : Generic π) :
    ∃ t : Jac π →ₗ[ℂ] (ℂ × ℂ), Function.Injective t := by
  by_cases p : Super π
  · exact ⟨0,fun _ _ _ => (p.jac h.ai).allEq ..⟩
  obtain ⟨α,β,g,hg⟩ := exists_occurs p
  obtain ⟨t,ht⟩ := ps_jac_emb α β
  exact ⟨t ∘ₗ jMap g,
    ht.comp (jMap_inj h.smooth (ps_smooth _ _) g (h.irred.injective hg))⟩

theorem ProbeDepth.dim_le_two {x y : XI q} (hp : ProbeDepth x y m) (h : Generic π) :
    Module.finrank ℂ (hp.probe π) ≤ 2 := by
  obtain ⟨t,ht⟩ := h.jac_emb
  have inj : Function.Injective (t ∘ₗ j π ∘ₗ (hp.probe π).subtype) :=
    fun a b e => Subtype.ext (hp.j_inj h.smooth a.property b.property (ht e))
  simpa using LinearMap.finrank_le_finrank_of_injective inj

end OAI.NumberTheory.Transcendence.Modularity.GLq
