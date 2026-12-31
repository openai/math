module

public import OAI.Topology.Langlands.WeilChain.Chain
public import OAI.NumberTheory.Langlands.Relative.Pull
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Assembling a Weil group from a tower of fundamental classes
-/

public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.WeilTower

open Topology.Langlands

open CFT Relative

variable (Γ : Type) [Group Γ] [TopologicalSpace Γ]

/-- A finite level. -/
structure Stage where
  G : Type
  [grp : Group G]
  [fin : Finite G]
  q : Γ →* G
  op : IsOpen (q.ker : Set Γ)
  onto : Function.Surjective q
  A : Type
  [cg : CommGroup A]
  [topo : TopologicalSpace A]
  [tg : IsTopologicalGroup A]
  [t2 : T2Space A]
  [sc : SecondCountableTopology A]
  ρ : Act G A
  continuous : ∀ g, Continuous (ρ g)
  u : H2 ρ
  fund : Fundamental ρ u

attribute [instance] Stage.grp Stage.fin Stage.cg Stage.topo Stage.tg Stage.t2 Stage.sc

variable {Γ}

/-- Stage transition (with properness on coefficients). -/
structure Step (s t : Stage Γ) where
  f : t.G →* s.G
  over : ∀ x, f (t.q x) = s.q x
  i : s.A →* t.A
  inf : IsInflation s.ρ t.ρ f i
  emb : IsEmbedding i
  norm : ProperNorm (t.ρ.comp f.ker.subtype)
  compat : H2.map s.ρ t.ρ f i inf.equivariant s.u = t.u ^ Nat.card f.ker

variable (s : ℕ → Stage Γ) (t : ∀ n, Step (s n) (s (n+1)))

/-- Abstract properties of the limiting group, with relative data. -/
structure Cone where
  W : Type
  [grp : Group W]
  [topo : TopologicalSpace W]
  [tg : IsTopologicalGroup W]
  [t2 : T2Space W]
  [sc : SecondCountableTopology W]
  gal : W →ₜ* Γ
  dense : DenseRange gal
  rel (n) : Relative ((s n).q.comp gal.toMonoidHom) (s n).ρ
  cls (n) : (rel n).cls = (s n).u
  onto (n) : (rel n).Onto
  proper (n) : (rel n).Proper
  refines (n) : (rel (n+1)).Refines (rel n) (t n).f (t n).i
  approx (w : ℕ → W) :
    (∀ᶠ n in atTop, (s n).q (gal (w n)) = 1 ∧ (rel n).ψ (w n) = 1) →
      Tendsto w atTop (𝓝 1)

attribute [instance] Cone.grp Cone.topo Cone.tg Cone.t2 Cone.sc

theorem exists_cone [CompactSpace Γ] [IsTopologicalGroup Γ]
    (sep : ∀ x, (∀ n, (s n).q x = 1) → x = 1) : Nonempty (Cone s t) := by
  let T (n) := (exists_realization (s n).u (s n).continuous).some
  choose d dp ds dq dc using fun n => exists_transition
    (by rw [(T (n+1)).cls]; exact (s (n+1)).fund)
    (T (n+1)).proper (T (n+1)).onto (t n).inf (t n).emb (t n).norm (T n)
    (by rw [(T (n+1)).cls]; exact (t n).compat)
  let E n := (T n).E
  let π := WeilChain.proj (E := E) d
  have onto := WeilChain.surjective (E := E) d ds
  have step : ∀ n w, (t n).f ((T (n+1)).p (π (n+1) w)) = (T n).p (π n w) := by
    intro n w
    rw [← dq]
    exact congrArg (T n).p (WeilChain.step (E := E) d w n)
  obtain ⟨g, gc, gd, gp⟩ := WeilChain.dense_ker (E := fun n => (s n).G) (fun n => (t n).f)
    (fun n => (s n).q) (fun n => (t n).over) (fun n => (s n).op) (fun n => (s n).onto) sep
    (fun n => (T n).p.comp (π n)) step
    (fun n => (T n).proper.isOpen.preimage (WeilChain.continuous (E := E) d n))
    (fun n => (T n).rel.surj.comp (onto n))
  choose R pull rc using fun n => (T n).rel.exists_pull_eq (q := (s n).q.comp g)
    (π n) (onto n) (fun w => (gp n w).symm)
  refine ⟨{
    W := WeilChain.limit (E := E) d
    sc := IsEmbedding.subtypeVal.secondCountableTopology
    gal := ⟨g, gc⟩
    dense := gd
    rel := R
    cls := fun n => (rc n).trans (T n).cls
    onto := fun n => (pull n).onto (T n).onto
    proper := fun n => (pull n).proper (T n).proper (WeilChain.proper (E := E) d dp n)
    refines := ?_
    approx := ?_ }⟩
  · intro n
    refine ⟨fun _ => ((t n).over _).symm, ?_⟩
    intro w
    have hw : ((s n).q.comp g) w = 1 := by
      rw [MonoidHom.comp_apply, ← (t n).over]
      exact w.prop
    let y : (t n).f.ker.comap (T (n+1)).p := ⟨π (n+1) w, by
      change (t n).f ((T (n+1)).p _) = 1
      rw [step]
      exact (gp n w).symm.trans hw⟩
    rw [(pull n).psi w hw, show π n w = d n y from (WeilChain.step (E := E) d w n).symm, dc n y]
    exact (pull (n+1)).trace_res (fun _ => (gp _ _).symm) _ _ _ rfl
  · intro w hw
    refine WeilChain.approx (E := E) d (hw.mono ?_)
    intro n hn
    rw [map_one]
    exact (T n).faithful _ ((gp n _).symm.trans hn.1) (((pull n).psi _ hn.1).symm.trans hn.2)

namespace Cone

variable {s t} (C : Cone s t)

/-- The kernels separate. -/
theorem separated (w : C.W) (h : ∀ n, (s n).q (C.gal w) = 1 ∧ (C.rel n).ψ w = 1) :
    w = 1 :=
  tendsto_nhds_unique tendsto_const_nhds (C.approx _ (.of_forall h))

/-- Assemble a central map. Continuity comes from the initial topology
on the Galois kernel. -/
theorem central [T2Space Γ]
    (sep : ∀ x, (∀ n, (s n).q x = 1) → x = 1)
    {D : Type} [Group D] [TopologicalSpace D] (a : ∀ n, D →ₜ* (s n).A)
    (inv : ∀ n d g, (s n).ρ g (a n d) = a n d)
    (compat : ∀ n d w, (s (n+1)).q (C.gal w) = 1 →
      (C.rel (n+1)).ψ w = a (n+1) d → (C.rel n).ψ w = a n d) :
    ∃ φ : D →ₜ* C.W, (∀ d, C.gal (φ d) = 1) ∧
      (∀ n d, (C.rel n).ψ (φ d) = a n d) ∧ (∀ d w, Commute w (φ d)) := by
  let K := C.gal.toMonoidHom.ker
  have kcl : IsClosed (K : Set C.W) := isClosed_eq C.gal.continuous continuous_const
  let p (n) := (s n).q.comp C.gal.toMonoidHom
  have one {w} (hw : w ∈ K) (n) : p n w = 1 := by
    change (s n).q (C.gal w) = 1
    rw [show C.gal w = 1 from hw, map_one]
  let b : K →* ∀ n, (s n).A := {
    toFun x n := (C.rel n).ψ x
    map_one' := funext fun n => (C.rel n).one
    map_mul' x y := funext fun n => (C.rel n).mul (one x.prop n) (one y.prop n) }
  have inj : Function.Injective b := by
    rw [injective_iff_map_eq_one]
    intro x hx
    exact Subtype.ext (C.separated x fun n => ⟨one x.prop n, congrFun hx n⟩)
  have ex (d : D) : ∃ x, b x = fun n => a n d := by
    let S (n) := {w | p n w = 1 ∧ (C.rel n).ψ w = a n d}
    have cp (n) : IsCompact (S n) := by
      have e : S n = Subtype.val '' ((C.rel n).kerHom ⁻¹' {a n d}) :=
        Set.ext fun w => ⟨fun h => ⟨⟨w, h.1⟩, h.2, rfl⟩, by
          rintro ⟨x, hx, rfl⟩
          exact ⟨x.prop, hx⟩⟩
      rw [e]
      exact ((C.proper n).isProperMap.isCompact_preimage isCompact_singleton).image
        continuous_subtype_val
    have dec (n) : S (n+1) ⊆ S n := by
      intro w hw
      refine ⟨?_, compat _ _ _ hw.1 hw.2⟩
      rw [(C.refines n).over, hw.1, map_one]
    obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S dec
      (fun n => C.onto n _) (cp 0) (fun n => (cp n).isClosed)
    rw [Set.mem_iInter] at hw
    exact ⟨⟨w, sep _ (fun n => (hw n).1)⟩, funext fun n => (hw n).2⟩
  choose f hf using ex
  have cf : Continuous f := by
    have bp (n) : IsProperMap (fun x => b x n) := by
      let j (x : K) : (p n).ker := ⟨x, one x.prop n⟩
      have jp : IsProperMap j := isProperMap_of_comp_of_t2
        (continuous_subtype_val.subtype_mk _) continuous_subtype_val kcl.isProperMap_subtypeVal
      exact (C.proper n).isProperMap.comp jp
    have bc : Continuous b := continuous_pi fun n => (bp n).continuous
    have emb : IsClosedEmbedding b := by
      rw [IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap]
      exact ⟨bc, inj, (isProperMap_of_comp_of_t2 bc (continuous_apply 0) (bp 0)).isClosedMap⟩
    rw [emb.isEmbedding.continuous_iff, show b ∘ f = _ from funext hf]
    exact continuous_pi fun n => (a n).continuous
  let g : D →* K := {
    toFun := f
    map_one' := inj (by rw [hf, map_one]; exact funext fun n => map_one (a n))
    map_mul' _ _ := inj (by rw [map_mul, hf, hf, hf]; exact funext fun n => map_mul (a n) _ _) }
  have eq (d n) : (C.rel n).ψ (f d) = a n d := congrFun (hf d) n
  refine ⟨⟨K.subtype.comp g, continuous_subtype_val.comp cf⟩,
    fun d => (f d).prop, fun n d => eq d n, ?_⟩
  intro d w
  let z : K := ⟨w * (f d).val / w, by
    change C.gal _ = 1
    rw [map_div, map_mul, show C.gal _ = 1 from (f d).prop, mul_one, div_self']⟩
  have : z = f d := by
    apply inj
    funext n
    change (C.rel n).ψ (w * _ / w) = (C.rel n).ψ _
    rw [(C.rel n).conj _ (one (f d).prop _), eq, inv]
  exact div_eq_iff_eq_mul.mp (congrArg Subtype.val this)

end Cone

end OAI.NumberTheory.Langlands.WeilTower
