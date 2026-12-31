module
import OAI.NumberTheory.Langlands.Satake.Zonal
import OAI.NumberTheory.Langlands.BZ.SegmentBasic
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
public import OAI.NumberTheory.Langlands.SphericalClassification
public import OAI.NumberTheory.Langlands.Satake.Torus
public import OAI.NumberTheory.Langlands.BZ.Classification
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.NumberTheory.Langlands.BZ.RankOne
import OAI.NumberTheory.Langlands.LocalChar.Finite

/-!
# Smooth spherical classification

Every support letter is unramified by embedding in induction,
taking fixed vectors, and ruling out higher rank cuspidal spherical
representations. Thus the Borel functional calculation of eigenvalues
applies. The remaining conclusions follow by BZ theory.
-/

public section

namespace OAI.NumberTheory.Langlands.Satake

open BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ} {π : SmRep (MGL n K)}

private lemma from_embed {x : Irr K} (e : x.Embeds π) :
    (x.Spherical → π.Spherical) ∧ ∀ {A}, Reads π A → Reads x.rep A := by
  obtain ⟨hx,f,hf⟩ := e
  subst n
  exact ⟨fun h => SmRep.Spherical.of_injective h f hf, fun r => r.pull f hf⟩

private lemma reads_one (χ : LocalChar K) :
    Reads (Irr.ofChar χ).rep {(χ (uniformizer K) : ℂ)} := by
  obtain ⟨e⟩ := Irr.rep_ofChar χ
  refine Reads.pull ?_ e.toHom e.injective
  refine ⟨fun _ => χ, by simp [packet], LinearMap.id, fun _ _ h => Subtype.ext h,
    fun u hu v => ?_, fun d v => ?_⟩
  · rw [(hasCentral_char χ).rho_one,det_of_mem_unip hu]
    simp
  · rw [(hasCentral_char χ).rho_one,det_diag]
    simp [eigenweight,borelDelta_apply,Finset.filter_singleton]


variable [SphericalTheory K]

set_option backward.isDefEq.respectTransparency.types false in
private lemma reads_induce (l : List (Letter K)) (h : ∀ z ∈ l, z.Unramified) :
    Reads (induce (l.map Letter.toIrr)) ((l : Multiset (Letter K)).map Letter.root) := by
  induction l with
  | nil =>
    change Reads (SmRep.trivial (MGL 0 K) ℂ) _
    refine ⟨fun _ => 1, by simp [packet], LinearMap.id, fun _ _ h => Subtype.ext h,
      fun _ _ _ => rfl, fun d v => ?_⟩
    change (v : ℂ) = eigenweight _ _ * v
    simp [eigenweight,borelDelta_apply]
  | cons z l ih =>
    have rz := reads_one z.toIrr.central
    rw [Irr.ofChar_central (x:=z.toIrr) (h z (by simp)).1] at rz
    exact rz.product (ih (fun _ g => h _ (List.mem_cons_of_mem _ g))) rfl

section
variable [SupportTheory K]

private lemma unr (x : Irr K) (h : x.Spherical) :
    ∀ z ∈ x.support, z.Unramified := by
  obtain ⟨l,e,g⟩ := x.embeds_induce_support
  rw [← e]
  intro z hz
  have s : z.toIrr.Spherical := (spherical_induce _).mp ((from_embed g).1 h) _
    (List.mem_map_of_mem hz)
  refine z.unramified_iff.mpr ⟨le_antisymm ?_ z.base.pos,s⟩
  exact rank_le_one z.toIrr.admissible s (BasicTheory.cuspidal_compact z.cuspidal)

lemma spherical_reads (x : Irr K) (h : x.Spherical) : Reads x.rep x.satake := by
  obtain ⟨l,e,g⟩ := x.embeds_induce_support
  rw [Irr.satake, ← e]
  exact (from_embed g).2 (reads_induce l fun _ hy => unr x h _ (by rw [← e]; exact hy))

end

omit [SphericalTheory K] in
lemma unram_root_inj {z w : Letter K} (hz : z.Unramified) (hw : w.Unramified)
    (e : z.root = w.root) : z = w :=
  Letter.toIrr_injective <| Irr.ext_rank_one hz.1 hw.1 (hz.2.ext hw.2 (Units.ext e))

omit [SphericalTheory K] in
lemma unram_root_norm {z : Letter K} (hz : z.Unramified) :
    ‖z.root‖ = (resCard K : ℝ) ^ (-z.exp) := by
  rw [Letter.root, LocalChar.norm_apply, coe_modulus_uniformizer,
    Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), ← z.slope_toIrr,
    Irr.slope, show z.toIrr.rank = 1 from hz.1]
  simp

private lemma map_injOn {α β : Type*} (P : α → Prop) (f : α → β)
    (hf : Set.InjOn f {x | P x}) (s t : Multiset α)
    (hs : ∀ x ∈ s, P x) (ht : ∀ x ∈ t, P x) (e : s.map f = t.map f) :
    s = t := by
  cases isEmpty_or_nonempty α
  · exact Multiset.map_injective (f:=f) (fun {x} => isEmptyElim x) e
  let g := Function.invFunOn f {x | P x}
  have h (w : Multiset α) (hw : ∀ x ∈ w, P x) : (w.map f).map g = w := by
    rw [Multiset.map_map,Multiset.map_congr rfl (f:=g ∘ f) (g:=id)
      (fun x hx => hf.leftInvOn_invFunOn (hw x hx)),
      Multiset.map_id]
  rw [← h s hs,e,h _ ht]


omit [LocalFld K] [IsUltrametricDist K] [SphericalTheory K] in
private lemma recover (m : Multiset (Seg K)) (h : ∀ s ∈ m, s.ht = 0) :
    m = (expand m).map Letter.toSeg := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons s m ih =>
    rw [← s.toSeg_toLetter_iff.mpr (h s (by simp)),expand_cons]
    rw [Letter.letters_toSeg]
    simp [← ih (fun z hz => h z (by simp [hz]))]

variable [BZ.Classification K]

private lemma ht (x : Irr K) (h : x.Spherical) :
    ∀ s ∈ x.blocks, s.ht = 0 :=
  (x.spherical_iff_height (unr x h)).mp h

private lemma blocks (x : Irr K) (h : x.Spherical) :
    x.blocks = x.support.map Letter.toSeg := by
  rw [← x.expand_blocks]; exact recover _ (ht x h)

set_option backward.isDefEq.respectTransparency.types false in
lemma data (x : Irr K) (h : x.Spherical) : Data x where
  unramified := unr x h
  ht := ht x h
  blocks := blocks x h
  hasSatake := (spherical_reads x h).hasSatake
  finrank := (spherical_reads x h).dimension h
  ext {y} hy e := by
    apply Irr.blocks_injective
    rw [blocks x h,blocks y hy,
      map_injOn _ _ (fun _ a _ b => unram_root_inj a b) _ _ (unr x h) (unr y hy) e]

  dual := by
    refine (x.dual.spherical_iff_height ?_).mpr ?_
    · rw [x.support_dual]
      intro z hz0
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hz0
      obtain ⟨hr,hu⟩ := unr x h z hz
      refine ⟨by simpa,?_⟩
      rw [z.toIrr_dual,Irr.central_dual]
      exact hu.inv
    · rw [x.blocks_dual]
      simpa using ht x h
  dual_satake := by
    simp [Irr.satake,x.support_dual,ContinuousMonoidHom.inv_apply,Letter.root,
      Letter.toIrr_dual,Irr.central_dual]
  twist {χ} hχ := by
    refine ((x.twist χ).spherical_iff_height ?_).mpr ?_
    · rw [x.support_twist]
      intro z hz0
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hz0
      obtain ⟨hr,hu⟩ := unr x h z hz
      refine ⟨by simpa,?_⟩
      rw [z.toIrr_twist,Irr.central_twist,show z.toIrr.rank = 1 from hr,pow_one]
      exact hu.mul hχ
    · rw [x.blocks_twist]
      simpa using ht x h
  twist_satake {χ} _ := by
    rw [Irr.satake,x.support_twist,Irr.satake,Multiset.map_map,Multiset.map_map]
    apply Multiset.map_congr rfl
    intro z hz
    simp only [Function.comp_apply,Letter.root,z.toIrr_twist,Irr.central_twist,
      show z.toIrr.rank = 1 from (unr x h z hz).1,pow_one]
    exact mul_comm ..


lemma reads_of_irred (hi : π.Irred) (h : π.Spherical) :
    Reads π (Irr.ofRep π).satake := by
  obtain ⟨e⟩ := (Irr.isIso_ofRep hi).symm
  exact (spherical_reads _ ((Irr.spherical_ofRep hi).mpr h)).pull e.toHom e.injective

section
omit [BZ.Classification K] [SphericalTheory K]

variable {ρ : HilbRep (MGL n K)}

omit [LocalFld K] in
private lemma lift_fixed {v : ρ} (h : v ∈ ρ.fixed (maxK n K)) :
    ∃ z ∈ ρ.sm.fixed (maxK n K), ρ.smVal z = v := by
  have : v ∈ ρ.smSub := ρ.mem_smSub.mpr
    (Filter.eventually_of_mem
      ((isOpen_maxK ..).mem_nhds (maxK n K).one_mem)
      (fun _ hk => h _ hk))
  exact ⟨⟨v,this⟩,fun k hk => ρ.smVal_injective (h k hk), rfl⟩

omit [LocalFld K] in
private lemma spherical_hilb (x : HilbDual (MGL n K)) :
    x.rep.sm.Spherical ↔ x.Spherical := by
  rw [SmRep.Spherical,HilbDual.Spherical,Submodule.ne_bot_iff,Submodule.ne_bot_iff]
  constructor
  · rintro ⟨z,hz,z0⟩
    exact ⟨_,fun k hk => congrArg x.rep.smVal (hz k hk),
      (map_ne_zero_iff _ x.rep.smVal_injective).mpr z0⟩
  · rintro ⟨v,hv,v0⟩
    obtain ⟨z,hz,rfl⟩ := lift_fixed hv
    exact ⟨z,hz,fun e => v0 (by rw [e,map_zero])⟩


private lemma hilb_eq {A} (x : HilbDual (MGL n K)) (hx : x.Spherical)
    (h : x.rep.sm.HasSatake A) : A = x.satake := by
  have a : x.rep.HasSatake A := by
    refine ⟨h.card, fun r hr v hv => ?_⟩
    obtain ⟨z,hz,rfl⟩ := lift_fixed hv
    simp_rw [← HilbRep.smVal_ρ]
    rw [← map_sum,h.hecke r hr hz,map_smul]
  have b : x.rep.HasSatake x.satake := by
    rw [HilbDual.satake,dite_eq_left (show ∃ B, x.rep.HasSatake B from ⟨_,a⟩)]
    exact Exists.choose_spec _
  obtain ⟨v,hv,v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  exact ext_eigen (K:=K) a.card b.card fun r hr =>
    smul_left_injective ℂ v0 ((a.hecke r hr hv).symm.trans (b.hecke r hr hv))

end

theorem classification (hir : ∀ {n} (x : HilbDual (MGL n K)), x.rep.sm.Irred) :
    Classification K where
  norm_root := unram_root_norm
  root_inj := unram_root_inj
  data := data _
  spherical u := (Irr.spherical_iff_height _ u).mpr
  prodAt h _ _ hi hj hx hy :=
    ((reads_of_irred hi hx).product (reads_of_irred hj hy) h).hasSatake
  spherical_toIrr x :=
    (Irr.spherical_ofRep (hir x)).trans (spherical_hilb x)
  satake_toIrr {_} _ hx :=
    hilb_eq _ hx (reads_of_irred (hir _) ((spherical_hilb _).mpr hx)).hasSatake

end OAI.NumberTheory.Langlands.Satake
